(** * Syntax — sintaxe abstrata anotada do MiniSol

    Transcrição da seção "Sintaxe abstrata do núcleo" de
    [docs/semantica/minisol.tex], na forma *anotada* sobre a qual a semântica
    da Parte II é definida: literais já calculados e com tipo, operações
    aritméticas com tipo e modo ([Chk]/[Wrap]) e nomes resolvidos.

    Fragmento do marco M1 (ADR 0006): tipos [bool], [uintN], [address] e
    [mapping]; variáveis locais e de estado; funções com chamadas internas;
    [if], [while], [break], [continue], [return], [unchecked], [require],
    [revert] e [assert] com mensagem literal; construtor e inicializadores;
    transações de chamada e de implantação.

    Primeiro incremento da F3b (ADR 0009): [intN] e [bytesM]; os operadores
    [-], [~], [**], [<<], [>>], [&], [|] e [^]; conversões ([conv], que na
    forma anotada também representa as conversões implícitas); acesso a um
    byte de [bytesM]; e o condicional [?:].

    Incremento 3a da F3b (ADR 0011): enums, structs e arrays em storage. Os
    tipos nomeados carregam a sua definição ([TEnum E n], [TStruct S τs]), e
    toda expressão de tipo referência denota storage (o seu valor é um
    caminho).

    Incremento 3b da F3b (ADR 0012): memória. [TMem τ] é uma referência para
    um objeto em memória de tipo [τ] (o [τ@memory] da especificação), e só
    aparece no topo de um tipo; um tipo referência sem marcador denota
    storage. A cópia de storage para memória é explícita ([EToMem]).

    Incremento 6 da F3b (ADR 0016): modificadores. A elaboração expande a
    cadeia de modificadores de cada função no corpo dela: [SMod] é uma
    instância de modificador e [SPlace] é o seu [_], que contém o restante da
    cadeia e o corpo da função.

    Incremento 7 da F3b (ADR 0017): ether e [payable]. [address payable]
    ([TAddrPay]), [msg.value], [address(this)], [e.balance], funções e
    construtor [payable].

    Incremento 8a da F3b (ADR 0018): tipos de contrato ([TContract D]) e
    chamadas externas de alto nível ([EExt], [SExt]). A chamada anotada traz a
    assinatura da função segundo o tipo estático do alvo: os tipos dos
    parâmetros e dos retornos e a mutabilidade.

    Incremento 8b da F3b (ADR 0019): [receive] e [fallback] ([c_receive],
    [c_fallback]), a chamada de baixo nível ([SLow]) e [try]/[catch]
    ([STry]).

    F11a (ADR 0026): [keccak256] sobre a codificação ABI de tipos valor
    ([EKeccak]).

    F13a (ADR 0031): [string] ([TString], valores [VStr]). Na forma anotada,
    [string] é um tipo valor imutável: uma local [string memory] e uma
    variável de estado [string] têm o mesmo tipo [TString], o valor é a
    própria sequência de bytes, e a cópia e o compartilhamento coincidem. As
    mensagens de [require] e [revert] são expressões [string], e a cláusula
    [catch Error(string memory x)] pode ligar a mensagem.

    F13b (ADR 0032): funções com vários retornos. [SCall] e [SExt] ligam os
    retornos a locais novas; as tuplas da forma concreta (desestruturação e
    [return] de tupla) são elaboradas nessas formas e em locais ocultas.

    ADR 0027: a atribuição composta [lv op= e] ([SOpAssign]) avalia [e]
    antes do lugar, como os dois geradores do solc. *)

From Stdlib Require Import ZArith Ascii String List.
Import ListNotations.

Definition ident := string.

(** ** Tipos *)

Inductive ty : Type :=
| TBool
| TUint (n : Z)            (** [uintN]; bem formado se [N ∈ {8, 16, ..., 256}] *)
| TInt (n : Z)             (** [intN]; mesmas larguras *)
| TBytes (m : Z)           (** [bytesM]; bem formado se [M ∈ {1, ..., 32}] *)
| TAddress
| TAddrPay                 (** [address payable] *)
| TString                  (** [string]: tipo valor imutável na forma anotada (ADR 0031) *)
| TContract (d : ident)    (** contrato ou interface [D]; o valor é um endereço *)
| TMapping (k v : ty)      (** só em storage; [k] é tipo valor *)
| TEnum (e : ident) (n : Z)            (** enum [E] com [n] membros (tipo valor) *)
| TStruct (s : ident) (fs : list ty)   (** struct [S] com os tipos dos campos *)
| TArray (t : ty) (n : Z)              (** [T[n]] *)
| TDArray (t : ty)                     (** [T[]] *)
| TMem (t : ty).                       (** [t memory]: referência para um objeto em memória *)

(** Princípio de indução para [ty], com hipótese de indução para os campos
    de [TStruct]. *)
Section TyInd.
  Variable P : ty -> Prop.
  Hypothesis HBool : P TBool.
  Hypothesis HUint : forall n, P (TUint n).
  Hypothesis HInt : forall n, P (TInt n).
  Hypothesis HBytes : forall m, P (TBytes m).
  Hypothesis HAddress : P TAddress.
  Hypothesis HAddrPay : P TAddrPay.
  Hypothesis HString : P TString.
  Hypothesis HContract : forall dname, P (TContract dname).
  Hypothesis HMapping : forall k v, P k -> P v -> P (TMapping k v).
  Hypothesis HEnum : forall e n, P (TEnum e n).
  Hypothesis HStruct : forall s fs, Forall P fs -> P (TStruct s fs).
  Hypothesis HArray : forall t n, P t -> P (TArray t n).
  Hypothesis HDArray : forall t, P t -> P (TDArray t).
  Hypothesis HMem : forall t, P t -> P (TMem t).

  Fixpoint ty_ind' (t : ty) : P t :=
    match t with
    | TBool => HBool
    | TUint n => HUint n
    | TInt n => HInt n
    | TBytes m => HBytes m
    | TAddress => HAddress
    | TAddrPay => HAddrPay
    | TString => HString
    | TContract dname => HContract dname
    | TMapping k v => HMapping k v (ty_ind' k) (ty_ind' v)
    | TEnum e n => HEnum e n
    | TStruct s fs =>
        HStruct s fs
          ((fix go (l : list ty) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | a :: l' => Forall_cons a (ty_ind' a) (go l')
              end) fs)
    | TArray t1 n => HArray t1 n (ty_ind' t1)
    | TDArray t1 => HDArray t1 (ty_ind' t1)
    | TMem t1 => HMem t1 (ty_ind' t1)
    end.
End TyInd.

(** ** Valores

    Todos os tipos valor exceto [bool] são inteiros. [VPtr s ks] é um caminho
    de storage relativo ao contrato em execução: a variável de estado [s]
    seguida dos seletores [ks] (seção "Storage" da especificação): chave de
    mapeamento (já codificada como inteiro), campo de struct e índice de
    array. [VRef r] é uma referência de memória. [VStr s] é uma string: a
    sequência de bytes [s] (cada [ascii] do Rocq é um byte, em UTF-8). *)

Inductive selector : Type :=
| SelKey (k : Z)
| SelField (i : nat)
| SelIdx (n : Z).

Inductive value : Type :=
| VBool (b : bool)
| VInt (z : Z)
| VPtr (s : ident) (ks : list selector)
| VRef (r : Z)
| VStr (s : string).

(** ** Expressões *)

(** Mutabilidade declarada de uma função (necessária já nas expressões: a
    chamada externa traz a do chamado). *)
Inductive mutability : Type := Pure | View | Nonpayable | Payable.

Definition is_payable (m : mutability) : bool :=
  match m with Payable => true | _ => false end.

(** A chamada a uma função [view] ou [pure] usa [STATICCALL]. *)
Definition is_static (m : mutability) : bool :=
  match m with Pure | View => true | _ => false end.

Inductive env_var : Type :=
| EvSender | EvTimestamp | EvNumber | EvPrevrandao
| EvValue                  (** [msg.value] *)
| EvThis.                  (** [address(this)] *)

Inductive unop : Type := UNot | UNeg | UBitNot.

Inductive binop : Type :=
| BAdd | BSub | BMul | BDiv | BMod
| BExp | BShl | BShr | BBitAnd | BBitOr | BBitXor
| BEq | BNe | BLt | BLe | BGt | BGe.

Inductive mode : Type := Chk | Wrap.

Inductive expr : Type :=
| ELit (t : ty) (v : value)
| EVar (x : ident)
| EState (s : ident)
| EEnv (a : env_var)
| EUn (op : unop) (t : ty) (m : mode) (e : expr)        (** [t]: tipo do operando *)
| EBin (op : binop) (t : ty) (m : mode) (e1 e2 : expr)
    (** [t]: o tipo comum dos operandos, ou o tipo da base em [**], [<<] e [>>] *)
| EConv (t1 t2 : ty) (e : expr)                         (** [conv(t2, e)] com [e : t1] *)
| EByteAt (m : Z) (e1 e2 : expr)                        (** [e1[e2]] com [e1 : bytesM] *)
| ECond (e0 e1 e2 : expr)                               (** [e0 ? e1 : e2] *)
| EAnd (e1 e2 : expr)
| EOr (e1 e2 : expr)
| EIndex (e1 e2 : expr)                                 (** [e1[e2]], [e1] mapeamento *)
| EArrIdx (e1 e2 : expr)                                (** [e1[e2]], [e1] array *)
| EField (e : expr) (i : nat)                           (** campo [i] da struct [e] *)
| ELength (e : expr)                                    (** [e.length], [e] array *)
| ECall (f : ident) (args : list expr)                  (** chamada interna *)
| EToMem (t : ty) (e : expr)        (** cópia para a memória de [e], em storage com tipo [t] *)
| EStruct (t : ty) (args : list expr)                   (** construtor da struct [t] *)
| ENew (t : ty) (e : expr)                              (** [new t[](e)] *)
| EBalance (e : expr)                                   (** [e.balance], [e : address] *)
| EExt (e0 : expr) (f : ident) (ps rs : list ty) (m : mutability) (ev : option expr)
    (args : list expr)
    (** [e0.f{value: ev}(args)]: chamada externa com um retorno; [ps], [rs] e
        [m] são os parâmetros, os retornos e a mutabilidade de [f] segundo o
        tipo de [e0] *)
| EKeccak (packed : bool) (ts : list ty) (args : list expr).
    (** [keccak256(abi.encode(args))] ou, com [packed],
        [keccak256(abi.encodePacked(args))]; [ts] são os tipos (valor) dos
        argumentos (F11a, ADR 0026) *)

(** Expressões que denotam lugares (seção "Lugares"). Alvos de atribuição
    são lugares com raiz numa variável (R-LVALUE). *)
Definition is_place (e : expr) : bool :=
  match e with
  | EVar _ | EState _ | EIndex _ _ | EArrIdx _ _ | EField _ _ => true
  | _ => false
  end.

(** ** Comandos *)

(** O destino do resultado de uma chamada de baixo nível: descartado, uma
    local [bool] nova ([(bool ok, ) = ...]) ou uma local existente
    ([(ok, ) = ...]). *)
Inductive ltarget : Type :=
| LtNone
| LtDecl (x : ident)
| LtSet (x : ident).

Inductive stmt : Type :=
| SDecl (t : ty) (x : ident) (init : option expr)
| SAssign (lv e : expr)
| SOpAssign (op : binop) (t : ty) (m : mode) (lv e : expr)
    (** [lv op= e] (ADR 0027): avalia [e], depois o lugar [lv] uma vez, lê o
        lugar, calcula [lv op e] com o tipo [t] e o modo [m] e grava *)
| SCall (f : ident) (args : list expr) (xs : list (option ident))
    (** [do f(args)]: chamada como comando; os retornos ligam as locais novas
        de [xs] (nenhuma se [xs] é vazia; F13b, ADR 0032) *)
| SBlock (ss : list stmt)
| SUnchecked (ss : list stmt)
| SIf (e : expr) (s1 s2 : stmt)
| SWhile (e : expr) (s : stmt)
| SBreak
| SContinue
| SReturn (e : option expr)
| SRequire (e : expr) (m : option expr)
    (** [require(e)] ou [require(e, m)], com a mensagem [m : string] *)
| SRevert (m : option expr)                (** [revert()] ou [revert(m)] *)
| SAssert (e : expr)
| SDelete (lv : expr)
| SPush (lv : expr) (e : option expr)      (** [lv.push(e)] ou [lv.push()] *)
| SPop (lv : expr)
| SEmit (ev : ident) (args : list expr)    (** [emit ev(args)] *)
| SRevertErr (er : ident) (args : list expr)            (** [revert er(args)] *)
| SRequireErr (e : expr) (er : ident) (args : list expr) (** [require(e, er(args))] *)
| SMod (ps : list (ident * ty)) (args : list expr) (body : list stmt)
    (** instância de modificador: liga os parâmetros [ps] aos argumentos e
        executa o corpo, em que o [_] já é um [SPlace]; um [return] no corpo
        encerra só a instância *)
| SPlace (ss : list stmt)
    (** o [_] de um modificador: executa o restante da cadeia ([ss]); um
        [return] em [ss] volta para depois do [_] *)
| SExt (e0 : expr) (f : ident) (ps rs : list ty) (m : mutability) (ev : option expr)
    (args : list expr) (xs : list (option ident))
    (** chamada externa como comando; os retornos ligam as locais novas de
        [xs], como em [SCall] *)
| SLow (k : ltarget) (ea ev : expr)
    (** [ea.call{value: ev}("")]: o resultado [bool] vai para [k] *)
| STry (e0 : expr) (f : ident) (ps rs : list ty) (m : mutability) (ev : option expr)
    (args : list expr) (rets : list (option ident)) (body : list stmt)
    (cerr : option (option ident * list stmt)) (cpanic : option (option ident * list stmt))
    (call : option (list stmt)).
    (** [try e0.f{value: ev}(args) returns (rets) { body } catch Error(string
        memory x) { cerr } catch Panic(uint256 x) { cpanic } catch { call }];
        os nomes de [rets] ligam os retornos (com os tipos [rs]), e as
        cláusulas [Error] e [Panic] podem ligar a mensagem e o código *)

(** A mensagem de [require] ou [revert] como lista de argumentos. *)
Definition msg_args (m : option expr) : list expr :=
  match m with Some e => [e] | None => [] end.

(** ** Declarações *)

Inductive visibility : Type := Public | External | Internal | Private.


(** [vd_immut]: variável [immutable] (ADR 0015). Constantes não chegam à
    forma anotada: a elaboração as substitui pelas suas expressões. *)
Record var_decl : Type := mkVar {
  vd_name : ident;
  vd_type : ty;
  vd_vis : visibility;
  vd_init : option expr;
  vd_immut : bool
}.

(** Retornos sem nome recebem nomes ocultos na elaboração. *)
Record fun_decl : Type := mkFun {
  fd_name : ident;
  fd_params : list (ident * ty);
  fd_rets : list (ident * ty);
  fd_vis : visibility;
  fd_mut : mutability;
  fd_body : list stmt        (** o corpo é sempre um bloco *)
}.

Record ctor_decl : Type := mkCtor {
  cd_params : list (ident * ty);
  cd_body : list stmt;
  cd_payable : bool
}.

(** Eventos e erros customizados (ADR 0014). Os tipos dos parâmetros estão
    na forma das locais: tipos valor ou referências em memória ([TMem]). Cada
    parâmetro de evento traz a marca [indexed]. O nome de um evento ou erro
    de outro contrato ou interface é qualificado ([D.E], F13c, ADR 0033); a
    assinatura ABI usa o nome simples ([base_name]). *)
Record event_decl : Type := mkEvent {
  ev_name : ident;
  ev_params : list (ty * bool)
}.

Record error_decl : Type := mkError {
  er_name : ident;
  er_params : list ty
}.

(** [receive] e [fallback] são declarações de função sem parâmetros nem
    retornos (ADR 0019); o nome não importa. *)
Record contract : Type := mkContract {
  c_name : ident;
  c_vars : list var_decl;
  c_funs : list fun_decl;
  c_ctor : option ctor_decl;
  c_events : list event_decl;
  c_errors : list error_decl;
  c_receive : option fun_decl;
  c_fallback : option fun_decl
}.

Definition program : Type := list contract.

(** O nome simples: a parte depois do último ponto ([base_name "D.E" = "E"]).
    Identificadores do Solidity não têm ponto; só os nomes qualificados que a
    elaboração escreve o têm (F13c, ADR 0033). *)
Fixpoint base_name_acc (x acc : string) : string :=
  match x with
  | EmptyString => acc
  | String a x' =>
      if Ascii.eqb a "."%char then base_name_acc x' EmptyString
      else base_name_acc x' (acc ++ String a EmptyString)
  end.

Definition base_name (x : string) : string := base_name_acc x EmptyString.

(** ** Busca de declarações *)

Fixpoint find_fun (fs : list fun_decl) (f : ident) : option fun_decl :=
  match fs with
  | [] => None
  | fd :: fs' => if String.eqb (fd_name fd) f then Some fd else find_fun fs' f
  end.

Fixpoint find_var (vs : list var_decl) (s : ident) : option var_decl :=
  match vs with
  | [] => None
  | vd :: vs' => if String.eqb (vd_name vd) s then Some vd else find_var vs' s
  end.

Fixpoint find_event (es : list event_decl) (ev : ident) : option event_decl :=
  match es with
  | [] => None
  | ed :: es' => if String.eqb (ev_name ed) ev then Some ed else find_event es' ev
  end.

Fixpoint find_error (es : list error_decl) (er : ident) : option error_decl :=
  match es with
  | [] => None
  | ed :: es' => if String.eqb (er_name ed) er then Some ed else find_error es' er
  end.

Fixpoint find_contract (P : program) (c : ident) : option contract :=
  match P with
  | [] => None
  | C :: P' => if String.eqb (c_name C) c then Some C else find_contract P' c
  end.

(** ** Princípio de indução para expressões

    [ECall] contém uma lista de expressões; o princípio gerado pelo Rocq não
    dá hipótese de indução para os argumentos. *)

Section ExprInd.
  Variable P : expr -> Prop.
  Hypothesis HLit : forall t v, P (ELit t v).
  Hypothesis HVar : forall x, P (EVar x).
  Hypothesis HState : forall s, P (EState s).
  Hypothesis HEnv : forall a, P (EEnv a).
  Hypothesis HUn : forall op t m e, P e -> P (EUn op t m e).
  Hypothesis HBin : forall op t m e1 e2, P e1 -> P e2 -> P (EBin op t m e1 e2).
  Hypothesis HConv : forall t1 t2 e, P e -> P (EConv t1 t2 e).
  Hypothesis HByteAt : forall m e1 e2, P e1 -> P e2 -> P (EByteAt m e1 e2).
  Hypothesis HCond : forall e0 e1 e2, P e0 -> P e1 -> P e2 -> P (ECond e0 e1 e2).
  Hypothesis HAnd : forall e1 e2, P e1 -> P e2 -> P (EAnd e1 e2).
  Hypothesis HOr : forall e1 e2, P e1 -> P e2 -> P (EOr e1 e2).
  Hypothesis HIndex : forall e1 e2, P e1 -> P e2 -> P (EIndex e1 e2).
  Hypothesis HArrIdx : forall e1 e2, P e1 -> P e2 -> P (EArrIdx e1 e2).
  Hypothesis HField : forall e i, P e -> P (EField e i).
  Hypothesis HLength : forall e, P e -> P (ELength e).
  Hypothesis HCall : forall f args, Forall P args -> P (ECall f args).
  Hypothesis HToMem : forall t e, P e -> P (EToMem t e).
  Hypothesis HStruct : forall t args, Forall P args -> P (EStruct t args).
  Hypothesis HNew : forall t e, P e -> P (ENew t e).
  Hypothesis HBalance : forall e, P e -> P (EBalance e).
  Hypothesis HExt : forall e0 f ps rs m ev args, P e0 ->
    (forall e, ev = Some e -> P e) -> Forall P args -> P (EExt e0 f ps rs m ev args).
  Hypothesis HKeccak : forall p ts args, Forall P args -> P (EKeccak p ts args).

  Fixpoint expr_ind' (e : expr) : P e :=
    match e with
    | ELit t v => HLit t v
    | EVar x => HVar x
    | EState s => HState s
    | EEnv a => HEnv a
    | EUn op t m e1 => HUn op t m e1 (expr_ind' e1)
    | EBin op t m e1 e2 => HBin op t m e1 e2 (expr_ind' e1) (expr_ind' e2)
    | EConv t1 t2 e1 => HConv t1 t2 e1 (expr_ind' e1)
    | EByteAt m e1 e2 => HByteAt m e1 e2 (expr_ind' e1) (expr_ind' e2)
    | ECond e0 e1 e2 => HCond e0 e1 e2 (expr_ind' e0) (expr_ind' e1) (expr_ind' e2)
    | EAnd e1 e2 => HAnd e1 e2 (expr_ind' e1) (expr_ind' e2)
    | EOr e1 e2 => HOr e1 e2 (expr_ind' e1) (expr_ind' e2)
    | EIndex e1 e2 => HIndex e1 e2 (expr_ind' e1) (expr_ind' e2)
    | EArrIdx e1 e2 => HArrIdx e1 e2 (expr_ind' e1) (expr_ind' e2)
    | EField e1 i => HField e1 i (expr_ind' e1)
    | ELength e1 => HLength e1 (expr_ind' e1)
    | ECall f args =>
        HCall f args
          ((fix go (l : list expr) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | a :: l' => Forall_cons a (expr_ind' a) (go l')
              end) args)
    | EToMem t e1 => HToMem t e1 (expr_ind' e1)
    | EStruct t args =>
        HStruct t args
          ((fix go (l : list expr) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | a :: l' => Forall_cons a (expr_ind' a) (go l')
              end) args)
    | ENew t e1 => HNew t e1 (expr_ind' e1)
    | EBalance e1 => HBalance e1 (expr_ind' e1)
    | EExt e0 f ps rs m ev args =>
        HExt e0 f ps rs m ev args (expr_ind' e0)
          (match ev as o return (forall e, o = Some e -> P e) with
           | Some e1 => fun e H => match H in _ = o return match o with Some e' => P e' | None => True end with
                                   | eq_refl => expr_ind' e1 end
           | None => fun e H => match H with end
           end)
          ((fix go (l : list expr) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | a :: l' => Forall_cons a (expr_ind' a) (go l')
              end) args)
    | EKeccak p ts args =>
        HKeccak p ts args
          ((fix go (l : list expr) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | a :: l' => Forall_cons a (expr_ind' a) (go l')
              end) args)
    end.
End ExprInd.

Section StmtInd.
  Variable P : stmt -> Prop.
  Hypothesis HDecl : forall t x init, P (SDecl t x init).
  Hypothesis HAssign : forall lv e, P (SAssign lv e).
  Hypothesis HCall : forall f args xs, P (SCall f args xs).
  Hypothesis HBlock : forall ss, Forall P ss -> P (SBlock ss).
  Hypothesis HUnchecked : forall ss, Forall P ss -> P (SUnchecked ss).
  Hypothesis HIf : forall e s1 s2, P s1 -> P s2 -> P (SIf e s1 s2).
  Hypothesis HWhile : forall e s, P s -> P (SWhile e s).
  Hypothesis HBreak : P SBreak.
  Hypothesis HContinue : P SContinue.
  Hypothesis HReturn : forall e, P (SReturn e).
  Hypothesis HRequire : forall e m, P (SRequire e m).
  Hypothesis HRevert : forall m, P (SRevert m).
  Hypothesis HAssert : forall e, P (SAssert e).
  Hypothesis HDelete : forall lv, P (SDelete lv).
  Hypothesis HPush : forall lv e, P (SPush lv e).
  Hypothesis HPop : forall lv, P (SPop lv).
  Hypothesis HEmit : forall ev args, P (SEmit ev args).
  Hypothesis HRevertErr : forall er args, P (SRevertErr er args).
  Hypothesis HRequireErr : forall e er args, P (SRequireErr e er args).
  Hypothesis HMod : forall ps args body, Forall P body -> P (SMod ps args body).
  Hypothesis HPlace : forall ss, Forall P ss -> P (SPlace ss).
  Hypothesis HExt : forall e0 f ps rs m ev args xs, P (SExt e0 f ps rs m ev args xs).
  Hypothesis HLow : forall kt ea ev, P (SLow kt ea ev).
  Hypothesis HTry : forall e0 f ps rs m ev args rets body cerr cpanic call,
    Forall P body ->
    (forall x b, cerr = Some (x, b) -> Forall P b) ->
    (forall x b, cpanic = Some (x, b) -> Forall P b) ->
    (forall b, call = Some b -> Forall P b) ->
    P (STry e0 f ps rs m ev args rets body cerr cpanic call).
  Hypothesis HOpAssign : forall op t m lv e, P (SOpAssign op t m lv e).

  Fixpoint stmt_ind' (s : stmt) : P s :=
    let fix go (l : list stmt) : Forall P l :=
      match l with
      | [] => Forall_nil P
      | a :: l' => Forall_cons a (stmt_ind' a) (go l')
      end in
    match s with
    | SDecl t x init => HDecl t x init
    | SAssign lv e => HAssign lv e
    | SOpAssign op t m lv e => HOpAssign op t m lv e
    | SCall f args xs => HCall f args xs
    | SBlock ss => HBlock ss (go ss)
    | SUnchecked ss => HUnchecked ss (go ss)
    | SIf e s1 s2 => HIf e s1 s2 (stmt_ind' s1) (stmt_ind' s2)
    | SWhile e s1 => HWhile e s1 (stmt_ind' s1)
    | SBreak => HBreak
    | SContinue => HContinue
    | SReturn e => HReturn e
    | SRequire e m => HRequire e m
    | SRevert m => HRevert m
    | SAssert e => HAssert e
    | SDelete lv => HDelete lv
    | SPush lv e => HPush lv e
    | SPop lv => HPop lv
    | SEmit ev args => HEmit ev args
    | SRevertErr er args => HRevertErr er args
    | SRequireErr e er args => HRequireErr e er args
    | SMod ps args body => HMod ps args body (go body)
    | SPlace ss => HPlace ss (go ss)
    | SExt e0 f ps rs m ev args xs => HExt e0 f ps rs m ev args xs
    | SLow kt ea ev => HLow kt ea ev
    | STry e0 f ps rs m ev args rets body cerr cpanic call =>
        HTry e0 f ps rs m ev args rets body cerr cpanic call (go body)
          (match cerr as o return (forall x b, o = Some (x, b) -> Forall P b) with
           | Some (x0, b0) => fun x b H =>
               match H in _ = o return match o with Some (_, b') => Forall P b' | None => True end with
               | eq_refl => go b0 end
           | None => fun x b H => match H with end
           end)
          (match cpanic as o return (forall x b, o = Some (x, b) -> Forall P b) with
           | Some (x0, b0) => fun x b H =>
               match H in _ = o return match o with Some (_, b') => Forall P b' | None => True end with
               | eq_refl => go b0 end
           | None => fun x b H => match H with end
           end)
          (match call as o return (forall b, o = Some b -> Forall P b) with
           | Some b0 => fun b H => match H in _ = o return match o with Some b' => Forall P b' | None => True end with
                                   | eq_refl => go b0 end
           | None => fun b H => match H with end
           end)
    end.
End StmtInd.
