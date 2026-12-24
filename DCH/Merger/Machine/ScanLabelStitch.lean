module

public import DCH.Merger.OldClipWings
public import DCH.Merger.ScanContact
public import DCH.Merger.Machine.ScanLabelWindow

/-! The clipped-chain update and both exterior pieces determine a
single represented tape. At most 18 labels are retired. Replacing its
center has a linear bound in the caller's packet length. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay CertificateDifference Cslib.Algorithms.Lean
open scoped Classical

variable {S T U : Finset Point} {G : Finset Shortcut} {L : List Point} {q : Point}
  {xs ys : List Physical.Cell} {a b : Physical.Cell}

open ApplyShortcuts SpliceView
variable {u v old : Physical.Cell} {pre post : List Physical.Cell} {tags : List EdgeNames} {V : Finset Point}
  {view : SpliceView}
local notation "prior_" => pre++u::old::v::post
local notation "current_" => pre++(u::xs++v::post)
local notation "before_" => UpperChain (discretize V G)
local notation "after_" => UpperChain (discretize T G)
local notation "center_" => centerPart after_ (Prod.fst (Physical.Cell.point u)) (Prod.fst (Physical.Cell.point v))

theorem center_sizes (edit : view.Valid V T) (shrunk : upperClosure T⊆upperClosure V)
    (low : view.leftEnd=some u.point) (high : view.rightEnd=some v.point)
    {marks : List MarkedVertex} (rep : ApplyShortcuts.Rep S V G marks) :
    (centerPart before_ u.point.1 v.point.1).length≤18 ∧
      List.length center_≤6*(view.fresh.length+2) := by
  obtain ⟨c,eq,recover⟩ := cursor_of_view marks view (rep.points.trans edit.before.canonical.symm)
  subst marks
  have small := old_center_bound c view.fresh rep (l:=u.point) (r:=v.point)
    (by rw [recover,low]) (by rw [recover,high])
  refine ⟨small,?_⟩
  have valid : (c.view view.fresh).Valid V T := by rw [recover];exact edit
  have coverage := (c.owners view.fresh).columns (c.correct view.fresh rep) valid shrunk rep.separate
  have hit : center_⊆(c.owners view.fresh).array.1 := by
    intro p m
    obtain ⟨vert,pos⟩ := List.mem_filter.mp m
    apply coverage.1 _ vert
    rw [recover]
    exact anchor_spans low high (of_decide_eq_true pos)
  have nd := (upperChain_increasing (discretize T G)).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  exact (list_size (nd.filter _) hit).trans coverage.2

structure LabelSplice (src : List Physical.Cell) (prior : List EdgeNames)
    (points : List Point) (labels : List EdgeNames) where
  left : List EdgeNames
  right : List EdgeNames
  old : List EdgeNames
  retired : old.length≤18
  split : prior=left++old++right
  updated : List.Forall₂ (NamesAt src) points (left++labels++right)

abbrev LabelSplice.tape {l m : List EdgeNames} (r : LabelSplice xs l L m) :=
  edgeView L (r.left++m++r.right) r.updated.length_eq

theorem LabelSplice.origin {l m : List EdgeNames} (r : LabelSplice xs l L m) : OriginTape xs r.tape :=
  edgeView_source r.updated

theorem label_stitch (edit : view.Valid V T) (shrunk : upperClosure T⊆upperClosure V)
    (low : view.leftEnd=some u.point) (high : view.rightEnd=some v.point)
    {marks : List MarkedVertex} (rep : ApplyShortcuts.Rep S V G marks)
    (ord : sortedCells (current_)) (len : xs.length=view.fresh.length)
    (prior : List.Forall₂ (NamesAt (prior_)) before_ tags) :
    let out := labelCenter u v xs post.head? center_
    Nonempty (LabelSplice (current_) tags after_ out.ret) ∧
    out.ret.length≤6*(xs.length+2) ∧ out.time≤80*xs.length+176 := by
  have le := ((edit.old_left_link low).2.2.1.trans (edit.old_right_link high).2.2.1).le
  let w : Wings (discretize V G) u.point.1 v.point.1 :=
    ⟨(leftPart before_ u.point.1).reverse,rightPart before_ v.point.1,List.reverse_reverse _,rfl⟩
  obtain ⟨front,back⟩ := w.transport edit low high
  rw [w.before] at front
  rw [w.after_] at back
  rw [column_partition _ (upperChain_increasing _) le,front,back] at prior
  have up : sortedView center_ := (upperChain_increasing _).filter _
  obtain ⟨⟨l,prev,r,eq,size,done⟩,count,work⟩ :=
    label_window prior ord up (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
      (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
      (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  have parts := column_partition after_ (upperChain_increasing _) le
  rw [←parts] at done
  obtain ⟨a,b⟩ := center_sizes edit shrunk low high rep
  exact ⟨⟨l,r,prev,by omega,eq,done⟩,by omega,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
