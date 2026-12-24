module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Output
import Mathlib.Tactic

/-! On a tiling, every interior meeting borders one reverse piece. Consecutive reverse pieces can meet only at a cut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}
variable {marks rest : List (Bool × EventAt w τ)} {change : Bool → Update.Query}
  {r : TieBookWrapper.Row} {i : ℕ}


open Set
variable {S T U V : Finset Point} {H : Finset Shortcut}
  {l r : ℝ} {a : SiteBand S T H} {bs : List (SiteBand S T H)}
  {d : Bool} {z : Point} {c : EdgeEquality S T H}

def Plain : SiteBand S T H → Prop
  | .ordinary (.inverted _ _) => False
  | _ => True

theorem plain (fit : List.Forall₂ (Fits τ) bs es) : ∀ a ∈ bs, Plain a := by
  induction fit with
  | nil => simp
  | cons fit _ ih =>
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · cases fit <;> trivial
    exact ih _ m

def negative (U : Finset Point) (a : SiteBand S T H) :=
  ∀ x ∈ Ioo a.lo a.hi, roof (UpperChain U) x < roof (UpperChain S) x

theorem within (m : (d,c) ∈ ends a) (ok : a.Sound U) (width : a.lo < a.hi) :
    c.point.1 ∈ Icc a.lo a.hi ∧ negative U a := by
  cases a with
  | ordinary => contradiction
  | reversed l r =>
    refine ⟨?_,ok.2.2⟩
    rcases List.mem_append.mp m with m|m
    · cases r with
      | cut => contradiction
      | equality e =>
        cases List.mem_singleton.mp m
        exact ⟨width.le,le_rfl⟩
    cases l with
    | cut => contradiction
    | equality e =>
      cases List.mem_singleton.mp m
      exact ⟨le_rfl,width.le⟩

theorem column_range (tile : SiteBand.Tiling U l r bs) (m : (d,c) ∈ bs.reverse.flatMap ends) :
    c.point.1 ∈ Icc l r := by
  obtain ⟨a,mem,occ⟩ := List.mem_flatMap.mp m
  obtain ⟨ok,left,width,right⟩ := tile.restrictions _ (List.mem_reverse.mp mem)
  exact Icc_subset_Icc left right (within occ ok width).1

theorem strictly {s : ℝ} (geom : Second.Geometry S T U H l r)
    (tile : SiteBand.Tiling U s r bs) (le : l ≤ s) :
    (bs.reverse.flatMap ends).Pairwise (fun x y => y.2.point.1 < x.2.point.1) := by
  induction tile with
  | nil => simp
  | @cons a r bs ok width tail ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.pairwise_append]
    refine ⟨ih geom (le.trans width.le),?_,?_⟩
    · cases a with
      | ordinary => simp [ends]
      | reversed l r =>
        cases l <;> cases r <;> simp [ends,endAt]
        exact width
    rintro ⟨d,c⟩ m ⟨k,e⟩ n
    obtain ⟨b,mem,occ⟩ := List.mem_flatMap.mp m
    obtain ⟨yes,lower,step,upper⟩ := tail.restrictions _ (List.mem_reverse.mp mem)
    obtain ⟨range,below⟩ := within n ok width
    obtain ⟨here,above⟩ := within occ yes step
    change e.point.1 < c.point.1
    apply lt_of_le_of_ne ((range.2.trans lower).trans here.1)
    intro eq
    have hi := range.2.antisymm (lower.trans (here.1.trans_eq eq.symm))
    have lo := here.1.antisymm (eq.symm.trans_le (range.2.trans lower))
    apply geom.reverse_joint e le upper (width.trans_eq hi.symm)
      ((eq.trans lo.symm).trans_lt step)
    · rw [hi];exact below
    rw [eq,←lo];exact above

theorem nearby (tile : SiteBand.Tiling U l r bs) {x : ℝ} :
    (x ∈ Ioc l r → ∃ a ∈ bs, x ∈ Ioc a.lo a.hi) ∧
    (x ∈ Ico l r → ∃ a ∈ bs, x ∈ Ico a.lo a.hi) := by
  induction tile with
  | nil => simp
  | @cons a r bs ok width tail ih =>
    constructor
    · intro m
      rcases le_or_gt x a.hi with hi|hi
      · exact ⟨a,List.mem_cons_self,m.1,hi⟩
      obtain ⟨b,mem,pos⟩ := ih.1 ⟨hi,m.2⟩
      exact ⟨b,.tail _ mem,pos⟩
    intro m
    rcases lt_or_ge x a.hi with hi|hi
    · exact ⟨a,List.mem_cons_self,m.1,hi⟩
    obtain ⟨b,mem,pos⟩ := ih.2 ⟨hi,m.2⟩
    exact ⟨b,.tail _ mem,pos⟩

theorem interior (geom : Second.Geometry S T U H l r)
    (tile : SiteBand.Tiling U l r bs) (good : ∀ a ∈ bs, Plain a)
    (pos : z.1 ∈ Ioo l r) (hulls : z ∈ upperHull S ∩ upperHull T) :
    ∃ e : Bool × EdgeEquality S T H, e ∈ bs.reverse.flatMap ends ∧ e.2.point = z := by
  have width := pos.1.trans pos.2
  obtain ⟨e,_,rfl⟩ := (tile.exact_equalities geom.roofSite width geom.cuts geom.gp geom.dis
    geom.spans (Ioo_subset_Icc_self pos)).mpr hulls
  by_contra none
  have normal (a : SiteBand S T H) (m : a ∈ bs) (here : e.point.1 ∈ Icc a.lo a.hi) :
      ∀ x ∈ Icc a.lo a.hi, roof (UpperChain S) x ≤ roof (UpperChain U) x := by
    obtain ⟨sound,low,mid,high⟩ := tile.restrictions a m
    cases a with
    | ordinary b =>
      cases b with
      | normal => exact sound.2
      | inverted => exact (good _ m).elim
    | reversed x y =>
      exfalso
      let a : SiteBand S T H := .reversed x y
      have one : SiteBand.Tiling U a.lo a.hi [a] := .cons a sound mid (.nil _)
      obtain ⟨f,hf,eq⟩ := (one.exact_equalities (geom.roofSite.restrict low high)
        mid geom.cuts geom.gp geom.dis (fun _ h => geom.spans _ (Icc_subset_Icc low high h)) here).mpr hulls
      rw [List.flatMap_singleton] at hf
      have mark (z : ReverseEnd S T H) (dir : Bool) (mem : f ∈ z.handles) : (dir,f) ∈ endAt dir z := by
        cases z
        · exact List.mem_singleton.mpr (congrArg (Prod.mk dir) (List.mem_singleton.mp mem))
        contradiction
      rcases List.mem_append.mp hf with h|h
      · exact none ⟨(true,f),List.mem_flatMap.mpr ⟨_,List.mem_reverse.mpr m,
          List.mem_append_right _ (mark _ _ h)⟩,eq⟩
      exact none ⟨(false,f),List.mem_flatMap.mpr ⟨_,List.mem_reverse.mpr m,
        List.mem_append_left _ (mark _ _ h)⟩,eq⟩
  obtain ⟨a,ma,la,ha⟩ := (nearby tile).1 ⟨pos.1,pos.2.le⟩
  obtain ⟨d,md,ld,hd⟩ := (nearby tile).2 ⟨pos.1.le,pos.2⟩
  exact geom.normal_joint e (tile.restrictions _ ma).2.1 (tile.restrictions _ md).2.2.2 la hd
    (fun x hx => normal _ ma ⟨la.le,ha⟩ x ⟨hx.1,hx.2.trans ha⟩)
    (fun x hx => normal _ md ⟨ld,hd.le⟩ x ⟨ld.trans hx.1,hx.2⟩)


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
