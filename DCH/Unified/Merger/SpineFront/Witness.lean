module
public import DCH.Unified.Merger.SpineFront.Tip
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {I : Inputs} {x : Data} {u : Name} {p : Point} {r : ℕ} {base : Heap}

/-- A shortcut whose defining point is the public right-lane point p. -/
def Tip (x : Data) (p : Point) :=
  ∃ c ∈ x.cuts true, c.left.point = real ∅ true p ∨ c.right.point = real ∅ true p

theorem has_tip (logic : Logical x I ∅ u) (graph : Graph x r base)
    (chords : Chords x true) (empty : I.left = []) (len : I.right.length = 5) :
    ∃ p ∈ I.right, Tip x p := by
  obtain ⟨τ,shape,⟨pad,cert,_⟩,pair⟩ := ((five logic.legal empty len).and
    (logic.geometry.and (History.from_logical logic true))).exists
  obtain ⟨k,mk⟩ := shape.nonempty pad.legal cert pair
  obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mk)
  have dir := cert.directions true
  obtain ⟨l,h,vl,vr⟩ := cut_vertices graph dir pad.legal chords mc ev
  obtain ⟨eff,safe⟩ := dir.active k mk
  have tip := shape.real_tip pad.legal vl vr eff safe
  rw [l,h] at tip
  have real_ (v : Loc) (m : v.point ∈ (x.lane true).map Loc.point)
      (hit : v.eval τ ∈ TieBookWrapper.encode τ true I.right) :
      ∃ p ∈ I.right, v.point = real ∅ true p := by
    obtain ⟨p,mp,eq⟩ := List.mem_map.mp hit
    have n : real ∅ true p ∈ (x.lane true).map Loc.point := by
      rw [logic.sources]
      have mem := List.mem_map_of_mem (f:=real ∅ true) mp
      simp only [source,ite_true,CertRefine.PerturbBridge.wrap,List.mem_cons,List.mem_append]
      tauto
    obtain ⟨z,mz,e⟩ := List.mem_map.mp n
    have same : z.eval τ = v.eval τ := by rw [Loc.eval,e];exact eq
    obtain ⟨w,mw,ew⟩ := List.mem_map.mp m
    have eq : z.eval τ = w.eval τ := same.trans (congrArg (TaggedPoint.eval τ) ew).symm
    have nd : ((x.lane true).map (Loc.eval τ)).Nodup := by
      rw [dir.source,pad.legal.side_canonical]
      exact (upperChain_increasing _).imp (fun h eq => h.ne (congrArg Prod.fst eq))
    cases List.inj_on_of_nodup_map nd mz mw eq
    exact ⟨_,mp,ew.symm.trans e⟩
  rcases tip with t|t
  · obtain ⟨p,m,e⟩ := real_ _ (chord_points chords mc).1 t
    exact ⟨p,m,c,mc,.inl e⟩
  obtain ⟨p,m,e⟩ := real_ _ (chord_points chords mc).2 t
  exact ⟨p,m,c,mc,.inr e⟩

theorem deletion (legal : I.Legal) (empty : I.left = []) (mp : p ∈ I.right) :
    PerturbedEdit I ∅ true p [] (I.replace true p []) ∅ false := by
  have chain := BaseChain.of_canonical legal.2
  have vis : I.visible = I.right := by simp [Inputs.visible,Inputs.points,empty,←legal.2]
  obtain ⟨pre,post,e⟩ := List.append_of_mem mp
  have inc := chain.increasing
  rw [e] at inc
  have off : p ∉ pre := fun m => ((List.pairwise_append.mp inc).2.2 _ m _ List.mem_cons_self).false
  have eq : (I.replace true p []).right = pre ++ post := by
    change splice p [] I.right = _
    rw [e,splice_at _ _ _ _ off,List.append_nil]
  have sub : (I.replace true p []).right.Sublist I.right := by
    rw [eq,e];exact (List.Sublist.refl pre).append (.cons _ (.refl _))
  have incSet : (I.replace true p []).right.toFinset ⊆ I.right.toFinset :=
    fun _ m => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp m))
  have ok : LegalReplace I true p [] := by
    refine ⟨mp,vis.symm ▸ mp,⟨legal.1,BaseChain.canonical ⟨chain.increasing.sublist sub,?_,by simp⟩⟩,
      upperClosure_mono incSet⟩
    intro q
    refine ⟨fun m => ?_,fun m => List.mem_toFinset.mp (upperVertices_subset _ m)⟩
    have v := (chain.vertices q).mp (sub.subset m)
    exact (upperVertex_iff_erase (List.mem_toFinset.mpr m)).mpr fun bad =>
      (upperVertex_iff_erase (List.mem_toFinset.mpr (sub.subset m))).mp v
        (upperClosure_mono (Finset.erase_subset_erase _ incSet) bad)
  simpa [Tie.prepare,Tie.retire,Tie.leader,empty,mp] using
    PerturbedEdit.replace legal (Tie.Flags.empty _) ok (by simp)

end DCH.Unified.Merger.SpineFront
