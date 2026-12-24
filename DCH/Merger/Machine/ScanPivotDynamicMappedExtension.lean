module

public import DCH.Merger.Machine.ScanPivotDynamicExtensionTrees
import Mathlib.Tactic

/-! The endpoint offsets refer to positions in the geometric view. Reconcile them with the actual pre-splice and post-splice source list decompositions. No new lookup by position occurs. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
open OracleArray.ProbeTree.Junction.Dynamic
variable {T V : Finset Point} {v : SpliceView} {s : Slice (SiteInput V)}
  {tab : CandidateTable T} {A B : Type} {pre tail fresh old new_ : List A} {a z b : A} {x : ℝ}
  {tree : Tower B 0} {d : Bool}

def AtHole (v : SpliceView) (d : Bool) (s : Slice (SiteInput V)) :=
  if d then s.first=v.prefixPart.length+2 else s.past=v.prefixPart.length+1

theorem mapped_extension (f : A → B)
    (base : AtHole v d s) (offset : pre.length=v.prefixPart.length)
    (packet : fresh.length=v.fresh.length)
    (prior : old=pre++[a,z,b]++tail) (post : new_=pre++(a::fresh)++b::tail)
    (was : old.length=s.data.size) (end_ : new_.length=tab.data.size)
    (held : items tree=((old.drop s.first).take s.size).map f) :
    let next := extendTree d tree (fresh.map f) v.fresh x
    let full := v.extensionSlice d tab s.first s.past x
    items next.1=(((new_.drop full.first).take full.size).map f) ∧
    next.2+bank next.1≤bank tree+11*v.fresh.length+6 := by
  let l := (pre++[a]).map f
  let r := (b::tail).map f
  have shape : if d then s.first=l.length+1 ∧ s.size≤r.length else s.past=l.length := by
    have bound := s.bound
    rw [prior] at was
    simp only [l,r,List.length_map,List.length_cons,List.length_append,List.length_nil] at was ⊢
    unfold AtHole at base
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte,Slice.size] at base ⊢ <;> omega
  have ready : items tree=((l++f z::r).drop s.first).take s.size := by
    rw [held,List.map_take,List.map_drop,prior]
    simp [l,r]
  have cap : l.length+(fresh.map f).length+r.length=tab.data.size := by
    rw [←end_,post]
    simp only [l,r,List.length_map,List.length_cons,List.length_append,List.length_nil]
    omega
  dsimp only
  rw [List.map_take,List.map_drop,show new_.map f=l++fresh.map f++r by rw [post];simp [l,r]]
  exact extend_tree shape (by simpa using packet) cap ready

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
