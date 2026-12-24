module

public import DCH.Parametric.ErasureBudget
import Mathlib.Tactic

/-! The work of assembling activity records and reading retired
handles, in addition to the measured secondary transactions. A simple
slot count pays for reading all source blocks, including empty ones. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {V : Type} {E : ℕ→ℕ}

theorem description_work (l r : Option Point) (ps : List Piece) :
    (describe l r (ps.map Piece.points)).time ≤ 17*lineCount ps+1 := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih =>
    let mid := some ((p.first::p.rest).getLastD p.first)
    let cut := (((ps.map Piece.points).head?).bind List.head?).or r
    have arcs := (arcStream_size l cut (p.first::p.rest)).2
    have tail := ih mid
    change (arcStream l cut (p.first::p.rest)).time+(describe mid r (ps.map Piece.points)).time+p.rest.length+8 ≤ _
    change _≤17*((p.first::p.rest)++(ps.flatMap Piece.points)).length+1
    simp only [List.length_append,List.length_cons] at arcs ⊢
    change _≤17*(ps.flatMap Piece.points).length+1 at tail; omega

def fanins (ps : List Promotion) := (ps.map (fun z => z.old.length)).sum

theorem promotion_extra (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) (s : Mutable V) (z : Promotion) :
    (Maintenance.promotion (degree j) hp point tag s z).time ≤ ((z.call tag).exec hp point tag j s).time+
      17*((z.old.map lineCount).sum+lineCount z.issued.born)+2*z.old.length+5 := by
  have cost := description_work none none z.issued.born
  have len : (retiredHandles tag z).length = (z.old.map lineCount).sum := by
    have eq (ps : List (List Piece)) : (ps.flatMap (fun bs => bs.flatMap (fun c => c.points.map tag))).length=(ps.map lineCount).sum := by
      induction ps with
      | nil => rfl
      | cons bs ps ih => simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.length_append,pieces_handles,ih]
    exact eq z.old
  change ((z.call tag).exec hp point tag j s).time+(describe none none (z.issued.born.map Piece.points)).time+2*(retiredHandles tag z).length+2*z.old.length+4 ≤ _
  rw [len]; omega

theorem publish_extra (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) (s : Mutable V) (ps : List Promotion) :
    (publishAll hp point tag (degree j) s ps).time ≤ (SecondaryCall.run hp point tag j s (ps.map (Promotion.call tag))).time+
      17*flow ps+2*fanins ps+6*ps.length+1 := by
  induction ps generalizing s with
  | nil => rfl
  | cons z ps ih =>
    let mid := ((z.call tag).exec hp point tag j s).ret
    have here := promotion_extra hp point tag j s z
    have tail := ih mid
    simp only [publishAll,List.map_cons,SecondaryCall.run,List.length_cons,flow,fanins,List.sum_cons] at ⊢
    change (Maintenance.promotion (degree j) hp point tag s z).time+(publishAll hp point tag (degree j) mid ps).time+1≤_
    change (publishAll hp point tag (degree j) mid ps).time≤_+17*(ps.map _).sum+2*(ps.map _).sum+6*ps.length+1 at tail
    dsimp only [mid] at tail ⊢
    omega

theorem Added.extra {σ rep dep} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) (s : Mutable V) (z : Added (σ:=σ) rep dep) :
    (applyAdded hp point tag (degree j) s z).time ≤ (SecondaryCall.run hp point tag j s (z.calls tag)).time+
      17*z.volume+2*fanins z.joins+6*z.joins.length+4 := by
  let born := reports none none z.singleton.born
  let first := transact hp point tag (degree j) s [] born
  have start := description_work none none z.singleton.born
  have tail := publish_extra hp point tag j first.ret z.joins
  change (describe none none (z.singleton.born.map Piece.points)).time+first.time+(publishAll hp point tag (degree j) first.ret z.joins).time+2 ≤
    first.time+(SecondaryCall.run hp point tag j first.ret (z.joins.map (Promotion.call tag))).time+
    17*(lineCount z.singleton.born+flow z.joins)+2*fanins z.joins+6*z.joins.length+4
  omega

theorem Removed.extra {σ rep dep} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) (s : Mutable V) (z : Removed (σ:=σ) rep dep) :
    (applyRemoved hp point tag (degree j) s z).time≤(SecondaryCall.run hp point tag j s (z.calls tag)).time+17*z.volume+4 := by
  cases key : z.patch with
  | none =>
    simp only [applyRemoved,Removed.calls,Removed.volume,key,SecondaryCall.run,SecondaryCall.exec,Option.map_none,Option.getD_none,Nat.mul_zero,Nat.add_zero]
    omega
  | some pat =>
    let gone := pat.retired.flatMap (fun c => c.points.map tag)
    let first := transact hp point tag (degree j) s gone (patchNew pat)
    let drop := discard hp point first.ret (tag z.primary.point)
    have cost := description_work pat.left pat.right pat.born
    have len : gone.length=lineCount pat.retired := pieces_handles ..
    simp only [applyRemoved,Removed.calls,key,Removed.volume,Option.map_some,Option.getD_some,SecondaryCall.run,SecondaryCall.exec]
    change first.time+drop.time+(describe pat.left pat.right (pat.born.map Piece.points)).time+2*gone.length+3≤
      first.time+(drop.time+0)+17*(lineCount pat.retired+lineCount pat.born)+4
    omega

theorem CarryStages.slot_balance {σ rep h} {old fresh : List (View h)} {bs : List (Birth (σ:=σ) rep)} {zs}
    (r : CarryStages old bs zs fresh) : fanins zs+fresh.length=old.length+zs.length := by
  induction r with
  | stop => simp [fanins]
  | @join b z bs zs final old frame r live same group result rank previous issued tail ih =>
    change z.old.length+fanins zs+final.length=(old++frame).length+(zs.length+1)
    simp only [List.length_append,previous,List.length_map] at ⊢
    simp only [List.length_cons] at ih; omega

theorem gather_widths {σ ops rep φ C dep} (hs : Merger.Spec (σ:=σ) ops rep φ C) (g : ℕ) (hg : 2≤g) (h : ℕ)
    (c : Cache Tree dep) (k : Cache (Block rep) dep) (base level : ℕ) (seed : Tree) (x : Block rep) (bs : Buckets (Route dep)) :
    let ps := (publish h c base seed bs (journal hs g level x (rankData k.get bs)).steps).changes
    2*ps.length≤fanins ps := by
  induction bs generalizing base level seed x with
  | nil => rfl
  | cons q qs ih =>
    by_cases stop : q.length+1<g
    · simp only [rankData,List.map_cons,journal,List.length_map,stop,ite_true,publish]; rfl
    · let src := x::q.map k.get
      let next := (group (BlockState.primary hs) src).ret
      let made := build base h (envelopeStream next).ret
      let ps := (publish h c made.ret.next made.ret.tree qs (journal hs g (level+1) next (rankData k.get qs)).steps).changes
      have tail := ih made.ret.next (level+1) made.ret.tree next
      change 2*ps.length≤fanins ps at tail
      simp only [rankData,List.map_cons,journal,List.length_map,stop,ite_false,publish,List.length_cons]
      change 2*(ps.length+1) ≤ (collect (seed::q.map c.get)).ret.length+fanins ps
      rw [(collect_ok _).1,List.length_map,List.length_cons,List.length_map]; omega

theorem add_slots {σ ops rep φ C H D j} {hs : Merger.Spec (σ:=σ) ops rep φ C} {A : Instance H D}
    (f : Frame hs A j) (p : Point) (big : 256≤j) (room : f.epoch.count+1≤2^(j+1)) (fresh : p ∉ f.epoch.lines) :
    let z := f.add p big room fresh
    let before := (f.store.views f.valid).length
    let after_ := (z.after.store.views z.after.valid).length
    fanins z.data.joins+after_=before+1+z.data.joins.length ∧ 2*z.data.joins.length≤fanins z.data.joins := by
  let z := f.add p big room fresh
  obtain ⟨_,_,_,stages⟩ := add_stages f p big room fresh
  have this_ := stages.slot_balance
  let g := degree j
  let h := rankBudget j
  let x := ((BlockState.primary hs).singleton p).ret
  let one := (build f.fresh h [p]).ret
  obtain ⟨raw,_,_,joins,_⟩ := add_origin hs f.store g h p z.data z.returned
  have js := birth_origin hs f.epoch.head g p z.data.primary raw
  change z.data.joins=(publish h f.chunks one.next one.tree f.epoch.head.ranks z.data.primary.births).changes at joins
  rw [js] at joins
  dsimp only
  exact ⟨this_,by change 2*z.data.joins.length≤_; rw [joins]; exact gather_widths hs g (epoch_parameters big).1 h f.chunks f.epoch.head.blocks one.next 0 one.tree x _⟩

end DCH.Parametric.Outer.Catalog
