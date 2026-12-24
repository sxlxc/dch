module

public import DCH.Merger.Machine.RangeOutput
public import DCH.Merger.PublicEqualityDamage
import Mathlib.Tactic

/-! With an empty opposite input, all points are visible throughout.
An edit retaining its coordinate has precisely that one insertion. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open scoped Classical
namespace Solo

theorem side_after (I : Inputs) (d : Bool) (p : Point) (L : List Point) :
    (I.replace d p L).side d=splice p L (I.side d) := by cases d <;> rfl

theorem other_after (I : Inputs) (d : Bool) (p : Point) (L : List Point) :
    (I.replace d p L).side (!d)=I.side (!d) := by cases d <;> rfl

theorem visible {I : Inputs} (d : Bool) (legal : I.Legal) (empty : I.side (!d)=[]) : I.visible=I.side d := by
  have side := legal.side_canonical d
  cases d <;> simp only [Inputs.side,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false] at side empty ⊢
  · simpa [Inputs.visible,Inputs.points,empty] using side.symm
  · simpa [Inputs.visible,Inputs.points,empty] using side.symm

theorem upperChain_eq {S T : Finset Point} (same : upperClosure S=upperClosure T) : UpperChain S=UpperChain T := by
  have eq := congrArg (fun s : Set Point => s.extremePoints ℝ) same
  have vert : vertexFinset S=vertexFinset T := by ext x; simp only [mem_vertexFinset]; rw [show upperVertices S=upperVertices T from eq]
  unfold UpperChain
  rw [vert]

theorem retain_one {I : Inputs} {d : Bool} {p : Point} {L : List Point} (legal : I.Legal)
    (edit : LegalReplace I d p L) (keep : p∈L) : L=[p] := by
  have same := upperChain_eq (edit.side_retained keep)
  rw [←edit.result.side_canonical d,←legal.side_canonical d] at same
  obtain ⟨pre,post,eq⟩ := List.append_of_mem edit.present
  have inc := (BaseChain.of_canonical (legal.side_canonical d)).increasing
  rw [eq] at inc
  have no : p∉pre := fun h => ((List.pairwise_append.mp inc).2.2 p h p List.mem_cons_self).false
  rw [side_after,eq,splice_at _ _ _ _ no] at same
  apply List.append_cancel_right (bs:=post)
  apply List.append_cancel_left (as:=pre)
  simpa only [List.append_assoc,List.singleton_append] using same

theorem edit_geometry {I : Inputs} {d : Bool} {p : Point} {L pre post : List Point}
    (legal : I.Legal) (edit : LegalReplace I d p L) (other : I.side (!d)=[]) (old : I.side d=pre++p::post) (remove : p∉L) :
    (I.replace d p L).side d=pre++L++post ∧ I.report (I.replace d p L)=L ∧
    ∀ q∈L, q∉I.side d := by
  have prior := visible d legal other
  have next := visible d edit.result ((other_after I d p L).trans other)
  have inc := (BaseChain.of_canonical (legal.side_canonical d)).increasing
  rw [old] at inc
  have no : p∉pre := fun h => ((List.pairwise_append.mp inc).2.2 p h p List.mem_cons_self).false
  have eq := (side_after I d p L).trans ((congrArg (splice p L) old).trans (splice_at _ _ _ _ no))
  have incl := (BaseChain.of_canonical (edit.result.side_canonical d)).increasing
  rw [eq] at incl
  have nd := incl.imp fun h e => h.ne (congrArg Prod.fst e)
  change (pre++L++post).Nodup at nd
  have mid (q : Point) (hq : q∈L) : q∉I.side d := by
    rw [old]; intro hm
    rcases List.mem_append.mp hm with left|tail
    · exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 q left q hq rfl
    · rcases List.mem_cons.mp tail with rfl|right
      · exact remove hq
      · exact (List.nodup_append.mp nd).2.2 q (List.mem_append_right _ hq) q right rfl
  refine ⟨eq,?_,mid⟩
  have zeroL : pre.filter (fun q => decide (q∉I.side d))=[] := List.filter_eq_nil_iff.mpr (fun q h => by
    have mem : q∈I.side d := old ▸ List.mem_append_left _ h
    simp [mem])
  have zeroR : post.filter (fun q => decide (q∉I.side d))=[] := List.filter_eq_nil_iff.mpr (fun q h => by
    have mem : q∈I.side d := old ▸ List.mem_append_right _ (.tail _ h)
    simp [mem])
  have keepL : L.filter (fun q => decide (q∉I.side d))=L := List.filter_eq_self.mpr (fun q h => by simp [mid q h])
  simp only [Inputs.report,prior,next,eq,List.filter_append,zeroL,zeroR,keepL,List.nil_append,List.append_nil]

end Solo
end DCH.Merger
