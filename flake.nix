{
  description = "Ag2O, an OxCaml toolchain for Agda";

  inputs.oxcaml.url = "github:oxcaml/oxcaml/5b5f19c242ee617ba50e88a43d89fb45afb744bd";
  inputs.nixpkgs.follows = "oxcaml/nixpkgs";

  outputs = { self, nixpkgs, oxcaml, ... }:
    let
      systems = [ "aarch64-darwin" "aarch64-linux" "x86_64-linux" ];
      forSystems = nixpkgs.lib.genAttrs systems;
      checkedCompiler = system: oxcaml.packages.${system}.oxcaml.override {
        withMerlin = false;
        withAstDependentLibs = false;
        withJsoo = false;
      };
    in {
      packages = forSystems (system: {
        oxcaml_checked = checkedCompiler system;
        # Keep an explicit upstream compiler build with and without its suite.
        oxcaml = (checkedCompiler system).overrideAttrs (_: { doCheck = false; });
        x =
          let pkgs = nixpkgs.legacyPackages.${system};
          in pkgs.ocamlPackages.buildDunePackage {
            pname = "agx-dev";
            version = "0.0.0";
            duneVersion = "3";
            doCheck = false;
            src = pkgs.lib.fileset.toSource {
              root = ./.;
              fileset = pkgs.lib.fileset.unions [
                ./dune-project ./dune-workspace ./LICENSE ./x
                ./.x/dune-project ./.x/dune ./.x/x.ml ./.x/x_test.ml
                ./.x/entry_test.ml ./.x/dev_environment.ml
                ./.x/dev_environment_test.ml ./.x/test_run.ml ./.x/test_run_test.ml
              ];
            };
            # The bootstrap source contains the launcher and its tests.
            postPatch = "printf '%s\\n' '(dirs :standard .x)' > dune";
          };
      });
      apps = forSystems (system: {
        x =
          let
            pkgs = nixpkgs.legacyPackages.${system};
            # The standalone launcher only uses the bundled Unix library.
            # Keep the full Dune package available through nix build .#x.
            launcher = pkgs.runCommandCC "agx-x" {
              nativeBuildInputs = [ pkgs.ocamlPackages.ocaml ];
            } ''
              cp ${./.x/dev_environment.ml} dev_environment.ml
              cp ${./.x/test_run.ml} test_run.ml
              cp ${./.x/x.ml} x.ml
              mkdir -p "$out/bin"
              ocamlopt -I +unix unix.cmxa dev_environment.ml test_run.ml x.ml \
                -o "$out/bin/agx-x"
            '';
          in {
            type = "app";
            program = "${launcher}/bin/agx-x";
          };
      });
      devShells = forSystems (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
        in {
          default = pkgs.mkShell {
            AGX_DEV_SHELL = "1";
            packages = with pkgs; [
              agda autoconf automake cargo coreutils jq opam pkg-config rsync rustc rustfmt which
            ];
          };
        });
    };
}
