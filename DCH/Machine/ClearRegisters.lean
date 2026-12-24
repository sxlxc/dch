module

public import DCH.Merger.Machine.BridgeScript
import Mathlib.Tactic

/-! Clear any fixed list of registers, preserving every heap record and
each port outside the list. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.ClearRegisters
open Merger.Physical.BridgeCode
open scoped Classical

def code (K : List (Fin R)) : Script R F := ops (K.map (fun r => .assignment (.clear r)))
def clean (s : Store R F) (K : List (Fin R)) : Store R F := ⟨fun r => if r∈K then .nil else s.reg r,s.heap⟩

theorem exec (s : Store R F) (K : List (Fin R)) : (code K).exec s=some (clean s K) := by
  induction K generalizing s with
  | nil => simp [code,ops,Script.exec,clean]
  | cons r rs ih =>
    change (some (s.put r .nil)).bind (code rs).exec=some (clean s (r::rs))
    rw [Option.bind_some,ih]
    change some (Store.mk _ _)=some (Store.mk _ _)
    congr 2
    funext i
    by_cases m : i∈rs <;> by_cases eq : i=r <;> simp [Store.put,m,eq,Function.update_of_ne]

theorem cost (K : List (Fin R)) : (code (F:=F) K).cost=2*K.length := by
  induction K with
  | nil => rfl
  | cons r rs ih => change 1+1+(code (F:=F) rs).cost=_;rw [ih];simp;omega

theorem runs (s : Store R F) (K : List (Fin R)) (link : Fin R) :
    ((code K).code link).Runs s (clean s K) (2*K.length) s.size := by
  rw [←cost (F:=F)];exact ((code K).sound link (exec s K)).1

end DCH.PointerMachine.ClearRegisters
