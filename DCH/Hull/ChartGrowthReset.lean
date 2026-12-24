module

public import DCH.Hull.ChartGrowthStart
import Mathlib.Tactic

/-! The complete global rebuild of §3.3. Replay starts from a null chart,
keeps all the old rows live, and releases those rows before returning. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D} {X : Index hp}

namespace Editor
variable (P : Editor X K)

def reset : Code K :=
  .seq (io 0) (start K) (.seq (io 0) P.replay (dispose K))

def rebuildFee (n : ℕ) (r : ℕ) :=
  2*K + 33 + n*(P.C*logBudget n+13) + 4*r

theorem reset_runs (s : Buffer K) {B old frame}
    (heap : s.heap=old ∪ frame) (apart : old.Disjoint frame)
    (live : s.reg (io 3)=.scalar (B : Finset Point).card) (retire : Retire old s.base B) :
    ∃ t data credit work, P.reset.Runs s t work (P.C*(1+B.card)+s.size) ∧
      t.heap=data ∪ frame ∧ data.Disjoint frame ∧
      P.state B B.card credit ⟨t.base.extra,data⟩ ∧
      work+credit ≤ P.rebuildFee B.card old.keys.card := by
  obtain ⟨ps,entries,nd,cover⟩ := retire.points
  have len : ps.length=B.card := by rw [←cover,List.toFinset_card_of_nodup nd]
  have points : Entries s.heap (s.reg (io 5)) ps := heap.symm ▸ entries.extend frame
  obtain ⟨a,setup,eq,regs,cur⟩ := start_runs s points (by rw [len,live])
  have blank : P.state ∅ (∅ : Finset Point).card 0 ⟨a.base.extra,∅⟩ := by rw [regs]; exact P.empty
  obtain ⟨b,data,c,k,loop,image,dis,rep,hd,paid⟩ := P.replay_runs a ps blank
    (old:=s.heap) (by simpa using eq) (Finmap.disjoint_empty _) cur
    (by simp) nd (n:=B.card) (by simp [len])
  rw [cover,Finset.empty_union] at rep
  rw [heap] at image dis
  obtain ⟨xs,chain,nodup,full,first⟩ := retire.records
  obtain ⟨t,free,kept,same⟩ := dispose_runs b image apart dis xs chain nodup full (hd.trans first)
  have go := Routine.seq_runs (io 0) setup (Routine.seq_runs (io 0) loop free)
  refine ⟨t,data,c,_,go.mono le_rfl ?_,kept,((Finmap.disjoint_union_right ..).mp dis).2,?_,?_⟩
  · have out : b.size ≤ P.C*(1+B.card)+s.size := loop.output_size
    exact max_le (Nat.le_add_left ..) (max_le le_rfl out)
  · rw [same];exact rep
  · rw [len] at paid
    unfold rebuildFee
    omega

end Editor

end DCH.Primal.Physical.ChartIndex.Growth
