module

public import DCH.Merger.ShortcutEdit
import Mathlib.Tactic

/-! Apply Shortcuts from cached ownership records. The two outer lists are
persistent tails. Only the replacement and its two guards are processed. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.ApplyShortcuts
open Set Overlay SpliceView
open scoped Classical

structure Cursor where
  before : List MarkedVertex
  left : Option MarkedVertex
  center : MarkedVertex
  right : Option MarkedVertex
  after : List MarkedVertex

def Cursor.chain (c : Cursor) := c.before++c.left.toList++[c.center]++c.right.toList++c.after
def Cursor.view (c : Cursor) (L : List Point) : SpliceView :=
  ⟨c.before.map MarkedVertex.p,c.left.map MarkedVertex.p,c.center.p,L,c.right.map MarkedVertex.p,c.after.map MarkedVertex.p⟩
def Cursor.owners (c : Cursor) (L : List Point) : AnchorOwners (c.view L) :=
  ⟨(c.left.getD c.center).owner,c.center.owner,(c.right.getD c.center).owner⟩

structure Rep (S T : Finset Point) (H : Finset Shortcut) (marks : List MarkedVertex) : Prop where
  points : marks.map MarkedVertex.p=UpperChain T
  owners : ∀v∈marks,v.Valid H
  effective : ∀ k∈H,k.effective T
  localCut : ∀ k∈H,k.Local (upperClosure S) (upperClosure T)
  separate : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))

theorem Cursor.correct {S T H} (c : Cursor) (L : List Point) (rep : Rep S T H c.chain) : (c.owners L).Correct H := by
  have center := rep.owners c.center (by simp [chain])
  refine ⟨?_,center,?_⟩
  · cases eq : c.left with
    | none => simpa only [owners,view,eq,Option.map_none,Option.getD_none] using center
    | some x => simpa only [owners,view,eq,Option.map_some,Option.getD_some] using (rep.owners x (by simp [chain,eq]))
  · cases eq : c.right with
    | none => simpa only [owners,view,eq,Option.map_none,Option.getD_none] using center
    | some x => simpa only [owners,view,eq,Option.map_some,Option.getD_some] using (rep.owners x (by simp [chain,eq]))

/-- A pair of persistent tails, the new local owner records, the clipped
window and the optional old handle to release. -/
structure Result where
  before : List MarkedVertex
  window : List MarkedVertex
  after : List MarkedVertex
  roof : List Point
  discard : Option Shortcut
  visits : ℕ

def Result.chain (r : Result) := r.before++r.window++r.after

def apply (c : Cursor) (L : List Point) : Result :=
  let v := c.view L
  let a := c.owners L
  let W := v.patch.map a.mark
  let hull := Scan.build (allCutSamples W)
  ⟨c.before,W,c.after,hull.1,a.retire,(a.candidates.length+6)*W.length+hull.2+4⟩

theorem apply_correct {S T U H} (c : Cursor) (L : List Point) (rep : Rep S T H c.chain)
    (edit : (c.view L).Valid T U) (shrinks : upperClosure U⊆upperClosure T) :
    let v := c.view L
    let out := apply c L
    let K := retain H out.discard
    Rep S U K out.chain ∧ (∀k,k∈K ↔ k∈H ∧ k.effective U) ∧
      clippedRegion (upperClosure U) K=clippedRegion (upperClosure U) H ∧
      (∀p : Point,v.Outside p.1 → (p∈frontier (clippedRegion (upperClosure U) K) ↔ p∈frontier (clippedRegion (upperClosure T) H))) ∧
      (∀ x,Spans v.patch x → roof out.roof x=roof (UpperChain (discretize U K)) x) ∧
      out.visits≤15*(L.length+2)+4 ∧ out.before=c.before ∧ out.after=c.after := by
  let v := c.view L
  let a := c.owners L
  let out := apply c L
  let K := retain H out.discard
  have owned := c.correct L rep
  have survives : ∀k,k∈K ↔ k∈H ∧ k.effective U := a.active_after edit owned rep.effective
  have region := clearance_after survives
  have projected : UpperChain (discretize U K)=UpperChain (discretize U H) := chain_eq_closure (by rw [discretize_exact,discretize_exact,region])
  have reg (z : MarkedVertex) (vert : z.p∈upperVertices U) (h : z.Valid H) : z.Valid K := by
    intro k;rw [h k,survives];constructor
    · rintro ⟨mem,above⟩;exact ⟨⟨mem,z.p,vert,above⟩,above⟩
    · exact fun w => ⟨w.1.1,w.2⟩
  have points : out.chain.map MarkedVertex.p=UpperChain U := by
    rw [edit.new_patch];simp [out,apply,Result.chain,Cursor.view,SpliceView.AnchorOwners.mark,List.map_map,Function.comp_def]
  have valid (z) (mem : z∈out.chain) : z.Valid K := by
    apply reg z (mem_upperChain.mp (points ▸ List.mem_map_of_mem mem))
    change z∈c.before++v.patch.map a.mark++c.after at mem
    rcases List.mem_append.mp mem with pre|tail
    · rcases List.mem_append.mp pre with first|mid
      · exact rep.owners z (by simp [Cursor.chain,first])
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mid;exact a.mark_valid owned edit shrinks rep.separate _ hp
    · exact rep.owners z (by simp [Cursor.chain,tail])
  have geometry := a.array_correct owned edit shrinks rep.separate
  have count : out.visits=a.array.2+v.patch.length+4 := by
    simp only [out,apply,a,v,AnchorOwners.array,List.length_map];ring
  refine ⟨⟨points,valid,fun k hk => ((survives k).mp hk).2,fun k hk => (rep.localCut _ ((survives _).mp hk).1).shrink Subset.rfl shrinks,?_⟩,
    survives,region,?_,?_,?_,rfl,rfl⟩
  · intro k hk j hj ne
    exact (rep.separate ((survives _).mp hk).1 ((survives _).mp hj).1 ne).mono (fun _ h => shrinks h) (fun _ h => shrinks h)
  · intro p ext_;rw [region];exact (edit.outside_clipped H ext_).2.2.symm
  · intro x dom;rw [projected];exact geometry.2.1 x dom
  · change out.visits≤15*(L.length+2)+4
    have ar : a.array.2≤14*(L.length+2) := geometry.2.2
    have size : v.patch.length≤L.length+2 := v.patch_length
    omega

private theorem lift_option {V : List MarkedVertex} {q : Option Point} (eq : V.map MarkedVertex.p=q.toList) :
    ∃o : Option MarkedVertex,o.toList=V ∧ o.map MarkedVertex.p=q := by
  cases q with
  | none => have e := List.map_eq_nil_iff.mp eq;exact ⟨none,e.symm,rfl⟩
  | some p =>
    obtain ⟨v,rfl,h⟩ := List.map_eq_singleton_iff.mp eq
    exact ⟨some v,rfl,congrArg some h⟩

theorem cursor_of_view (marks : List MarkedVertex) (v : SpliceView) (same : marks.map MarkedVertex.p=v.oldList) :
    ∃c : Cursor,c.chain=marks ∧ c.view v.fresh=v := by
  obtain ⟨beforeRight,after,eq,front,tail⟩ := List.map_eq_append_iff.mp same
  obtain ⟨beforeOld,right,eq₁,front',rt⟩ := List.map_eq_append_iff.mp front
  obtain ⟨untilOld,one,eq₂,front'',old⟩ := List.map_eq_append_iff.mp front'
  obtain ⟨before,left,eq₃,first,lf⟩ := List.map_eq_append_iff.mp front''
  obtain ⟨center,one_,at_⟩ := List.map_eq_singleton_iff.mp old
  obtain ⟨l,sl,el⟩ := lift_option lf
  obtain ⟨r,sr,er⟩ := lift_option rt
  refine ⟨⟨before,l,center,r,after⟩,?_,?_⟩
  · simp only [Cursor.chain,eq,eq₁,eq₂,eq₃,one_,sl,sr]
  · simp only [Cursor.view,first,el,at_,er,tail]

/-- The public call supplies the old mark list and a legal replacement.
The locator singles out its cursor. The two possible outcomes cover all
legal public inputs, including a retained point and the empty new chain. -/
theorem legal_apply {I : Inputs} {d : Bool} {p : Point} {L : List Point} {S H marks}
    (old : I.Legal) (legal : LegalReplace I d p L) (rep : Rep S (I.side d).toFinset H marks) :
    (L=[p] ∧ I.replace d p L=I) ∨ ∃c : Cursor,c.chain=marks ∧ c.center.p=p ∧
      let out := apply c L
      let K := retain H out.discard
      let U := ((I.replace d p L).side d).toFinset
      Rep S U K out.chain ∧ (∀k,k∈K ↔ k∈H ∧ k.effective U) ∧
      (∀x,Spans (c.view L).patch x → roof out.roof x=roof (UpperChain (discretize U K)) x) ∧
      out.visits≤15*(L.length+2)+4 := by
  by_cases keeps : p∈L
  · exact .inl (legal.singleton_of_mem old keeps)
  obtain ⟨v,valid,former,_,name,fresh⟩ := legal.splice_view old keeps
  have canonical := (old.side_canonical d).symm
  obtain ⟨c,src,shape⟩ := cursor_of_view marks v (rep.points.trans (canonical.trans former.symm))
  rw [fresh] at shape
  have result := apply_correct c L (src ▸ rep) (shape ▸ valid) legal.shrinking
  exact .inr ⟨c,src,(congrArg SpliceView.old shape).trans name,result.1,result.2.1,result.2.2.2.2.1,result.2.2.2.2.2.1⟩

end DCH.Merger.ApplyShortcuts
