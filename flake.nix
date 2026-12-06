{
  description = "Lemora: Nix-first Lean research workspace";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";
  outputs = { self, nixpkgs }: let
    systems = [ "x86_64-linux" "aarch64-linux" ];
    each = nixpkgs.lib.genAttrs systems;
  in {
    devShells = each (system: let
      pkgs = import nixpkgs { inherit system; };
      lemora = pkgs.writeShellScriptBin "lemora" (builtins.readFile ./scripts/lemora.sh);
    in {
      search = pkgs.mkShell { packages = with pkgs; [ rustc cargo ]; };
      paper = pkgs.mkShell { packages = [ pkgs.texlive.combined.scheme-small ]; };
      default = pkgs.mkShell {
        packages = with pkgs; [
          lemora elan git gh curl jq python3 bash coreutils findutils gnugrep gnused
          cacert zstd unzip gnutar gawk
        ];
      };
    });
  };
}
