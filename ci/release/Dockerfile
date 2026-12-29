# Ambiente que compila o binário da release (ADR 0041): Ubuntu 22.04 (glibc 2.35), para o binário
# rodar nele e em sistemas mais novos, com o GHC e o cabal do ADR 0001. Usado por
# scripts/build-release.sh, que passa as versões.
FROM ubuntu:22.04

ARG GHC_VERSION
ARG CABAL_VERSION

RUN apt-get update -q \
 && DEBIAN_FRONTEND=noninteractive apt-get install -y -q --no-install-recommends \
      ca-certificates curl git xz-utils build-essential pkg-config \
      libffi-dev libgmp-dev libncurses-dev zlib1g-dev \
 && rm -rf /var/lib/apt/lists/*

# Em /opt, para o usuário do runner (e não o root) compilar com eles.
ENV GHCUP_INSTALL_BASE_PREFIX=/opt
RUN curl --proto '=https' --tlsv1.2 -sSf https://get-ghcup.haskell.org -o /tmp/ghcup.sh \
 && BOOTSTRAP_HASKELL_NONINTERACTIVE=1 BOOTSTRAP_HASKELL_MINIMAL=1 sh /tmp/ghcup.sh \
 && /opt/.ghcup/bin/ghcup install ghc "$GHC_VERSION" --set \
 && /opt/.ghcup/bin/ghcup install cabal "$CABAL_VERSION" --set \
 && rm -rf /tmp/ghcup.sh /opt/.ghcup/cache/* /opt/.ghcup/tmp/*

ENV PATH=/opt/.ghcup/bin:$PATH LANG=C.UTF-8
