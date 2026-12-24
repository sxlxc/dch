module

public import DCH.Merger.Machine.ReplacementPacket
import Mathlib.Tactic

/-! Any packet base that already belonged to the caller heap was
explicitly supplied for reuse at its own coordinate. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Native
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

theorem marshal_keys (P : Program) (s : P.machine.State) (reuse : Point → Option ℕ) (L : List Point) :
    s.heap.keys⊆(P.marshalUsing s reuse L).state.heap.keys := by
  induction L with
  | nil => exact fun _ h => h
  | cons p ps ih =>
    intro i hi
    have member := ih hi
    cases v : reuse p <;> simp [Program.marshalUsing,v,Program.allocPair,Finmap.mem_keys,Finmap.mem_keys.mp member]

theorem reused (P : Program) (s : P.machine.State) (reuse : Point → Option ℕ) (L : List Point) {p : Point} {i : ℕ}
    (row : (p,i)∈(P.marshalUsing s reuse L).bases) (old : i∈s.heap.keys) : reuse p=some i := by
  induction L with
  | nil => simp [Program.marshalUsing] at row
  | cons q qs ih =>
    cases chose : reuse q with
    | none =>
      simp only [Program.marshalUsing,chose,List.mem_cons,Prod.mk.injEq] at row
      rcases row with ⟨rfl,eq⟩|tail
      · exact False.elim (fresh_not_mem _ (eq ▸ marshal_keys P s reuse qs old))
      · exact ih tail
    | some j =>
      simp only [Program.marshalUsing,chose,List.mem_cons,Prod.mk.injEq] at row
      rcases row with ⟨rfl,rfl⟩|tail
      · exact chose
      · exact ih tail

theorem input_bases_private {N : ℕ} {a : Link.Bytecode N} {ca la ra} {s : (withCode a).State}
    {I dir l r A B es d p L xs reuse m}
    (data : Input (memory s) m xs ((Branch.native a ca la ra).marshalUsing s reuse L).bases I dir l r A B es d p L)
    (policy : ∀ q∈L,∀ i,reuse q=some i → (basesOf A B).owns I q i) :
    ∀ v∈xs,v.base∉[dir,l,r] := by
  intro v hv hdr
  have pair := data.bases ▸ List.mem_map_of_mem (f:=fun z : Cell => (z.point,z.base)) hv
  have prior : v.base∈s.heap.keys := Retained.root_live data.ready hdr
  have reuse_ := reused (Branch.native a ca la ra) s reuse L (p:=v.point) (i:=v.base) pair prior
  obtain ⟨t,mem,id⟩ := policy v.point (data.source ▸ List.mem_map_of_mem (f:=Cell.point) hv) v.base reuse_
  obtain ⟨w,hw,eq⟩ := data.ready.find mem
  have bid : w.base=v.base := (data.ready.base_id hw).symm.trans (eq ▸ id)
  exact data.ready.reserved hdr (List.mem_append_right _ (bid ▸ List.mem_map_of_mem (f:=Cell.base) (Retained.side_in (d:=t) hw)))

end DCH.Merger.Physical.Native
