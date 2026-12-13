{
  description = "14-fraction common-denominator unary FRACTRAN self-interpreter and Rocq proof";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/78cc855faf4382e44b781c23bf9f456b924ef0e2";
  outputs = { self, nixpkgs }:
    let
      each = nixpkgs.lib.genAttrs [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      tools = pkgs: [ pkgs.rocq-core_9_0 pkgs.rocqPackages_9_0.stdlib pkgs.python3 pkgs.nodejs pkgs.gnumake ];
    in {
      devShells = each (system: let pkgs = nixpkgs.legacyPackages.${system}; in {
        default = pkgs.mkShell { packages = tools pkgs; };
      });
      checks = each (system: let pkgs = nixpkgs.legacyPackages.${system}; in {
        proof = pkgs.runCommand "fractran-verified" { nativeBuildInputs = tools pkgs; } ''
          cp -r ${self} source
          chmod -R u+w source
          cd source
          make check
          mkdir -p $out
          cp proof/*.vo $out/
        '';
      });
      packages = each (system: { default = self.checks.${system}.proof; });
    };
}
