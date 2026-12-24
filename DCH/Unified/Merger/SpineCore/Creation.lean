module
public import DCH.Unified.Merger.SpineCore.FirstLink
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Returned values)

/-- Even requiring only the left pointer on every crossing is too strong.
The claim quantifies over all hardware programs and all linear constants. -/
theorem no_total_creation :
    ¬ ∃ (create : Routine R_core 10) (C : ℕ),
      ∀ (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap) (a b : List ℕ),
      I.Legal → s.heap = f → DirStored10 d f I.points →
      Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a →
      Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b →
      a.Nodup → b.Nodup →
      ∃ t r u k h w, create.Runs s t w (C * volume I + f.keys.card) ∧
        t.reg ⟨9,by have := hregs;omega⟩ = .ptr r ∧
        (∃ x base tab g, LiveGraph x r base g tab ∧ Logical x I ∅ u ∧ Bases d I x g ∧
          k = charge I x ∧ SpineOverlay x g h ∧
          ∀ z ∈ x.both, ∀ o ∈ z.owner, ∃ row j, h.lookup o.addr = some row ∧ row 6 = .ptr j) ∧
        Returned (values d I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
        w + k ≤ C * volume I := by
  rintro ⟨create,C,run⟩
  let d : Directory := ⟨fun _ => 0,fun _ => 0,fun _ => none⟩
  let s : Store R_core 10 := ⟨fun _ => .nil,∅⟩
  obtain ⟨_,_,_,_,_,_,_,_,⟨x,_,_,_,_,logic,_,_,ov,all⟩,_⟩ := run d ⟨[],[]⟩ s ∅ [] []
    (PhysMergerStep.single_legal (0,0)).2.2 rfl (by simp [DirStored10,Inputs.points])
    rfl rfl (by simp) (by simp)
  obtain ⟨τ,⟨cert,pad⟩,geo,bd⟩ := ((logic.cert.and (TieBookWrapper.padded logic.legal ∅)).and
    (ov.geometry.and (boundary_owner logic))).exists
  obtain ⟨c,geom⟩ := geo _ cert
  obtain ⟨z,m,o,n,_,row,lk,nil⟩ := first_null cert pad.legal geom bd
  obtain ⟨q,j,rd,ptr⟩ := all z m o n
  obtain rfl := Option.some.inj (rd.symm.trans lk)
  exact nomatch nil.symm.trans ptr

end DCH.Unified.Merger.SpineCore
