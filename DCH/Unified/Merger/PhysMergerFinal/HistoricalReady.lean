module
public import DCH.Unified.Merger.PhysMergerFinal.Ready
public import DCH.Unified.Merger.SpineFront.GuardHistory
import all DCH.Unified.Merger.SpineFront.Layout
import Mathlib.Tactic

/-! A sufficient condition for repeated edits expressed entirely in the
two current lanes and their stored shortcut definitions. At a missing
endpoint only the first clipped vertex matters. If it cannot be selected
as a pivot, the clipped run has a usable guard for every legal edit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Name)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {x y : Data} {h : Heap} {D : Directory} {d : Bool}

/-- The physical witness can have arbitrary prepared flags. All interpretation
choices of the same heap agree on the tagged definitions of the cuts. -/
structure HistoricalLayout (x : Data) (root : ℕ) (I : Inputs) (K : Finset Point)
    (u : Name) (h : Heap) : Prop where
  physical : ∃ base g tab, LiveGraph x root base g tab ∧ SpineOverlay x g h
  logical : Logical x I K u
  header : h.lookup root = some (headerRow x)

namespace HistoricalLayout

/-- The canonical record layout underlying the current projected slab.
The heap may differ only in marker storage. -/
theorem of_slab {b flip p xs f s owned ext a lo hi rows l r}
    (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r) :
    ∃ prior, HistoricalLayout x root I K u prior := by
  obtain ⟨prior,_,_,base,tab,g,live,logic,_,_,ov,hdr⟩ := post.source
  exact ⟨prior,⟨base,g,tab,live,ov⟩,logic,hdr⟩
open ArchivePath

private theorem cuts_on (a : HistoricalLayout x root I K u h)
    (b : HistoricalLayout y root I K u h) (d : Bool) :
    (x.cuts d).map Cut.addr = (y.cuts d).map Cut.addr := by
  obtain ⟨_,_,_,live,ov⟩ := a.physical
  obtain ⟨_,_,_,live',ov'⟩ := b.physical
  apply SpineFront.unique (SpineFront.walk ov.toMask (paths live d .cut))
    (SpineFront.walk ov'.toMask (paths live' d .cut))
  have headers := Option.some.inj (a.header.symm.trans b.header)
  cases d
  · exact congrFun headers 6
  exact congrFun headers 7

/-- The two definition rows are addressed through fields zero and one.
The overlay never alters the three fields encoding a tagged point. -/
private theorem read_tip (a : HistoricalLayout x root I K u h) {c : Cut}
    (mc : c ∈ x.cuts d) (right : Bool) :
    let q := if right then c.right.point else c.left.point
    let j : Fin 10 := if right then 1 else 0
    ∃ row i tip, h.lookup c.addr = some row ∧ row j = .ptr i ∧ h.lookup i = some tip ∧
      ∀ f : Fin 10, f.val < 3 → tip f = cutPointRow q f := by
  obtain ⟨_,_,_,live,ov⟩ := a.physical
  obtain ⟨left,rightDef⟩ := live.cut_points mc
  obtain ⟨_,_,read⟩ := live_cut_row live (show TieBookWrapper.Split _ _ ∅ from
    ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩) mc
  obtain ⟨_,lk,keep⟩ := ov.read read
  cases right
  · obtain ⟨_,tip,same⟩ := ov.read left
    exact ⟨_,_,_,lk,(keep 0 (by decide)).trans rfl,tip,fun f n => same f (by omega)⟩
  obtain ⟨_,tip,same⟩ := ov.read rightDef
  exact ⟨_,_,_,lk,(keep 1 (by decide)).trans rfl,tip,fun f n => same f (by omega)⟩

theorem cut_fields (a : HistoricalLayout x root I K u h)
    (b : HistoricalLayout y root I K u h) {c : Cut} (mc : c ∈ y.cuts d) :
    ∃ z ∈ x.cuts d, z.left.point = c.left.point ∧ z.right.point = c.right.point := by
  have m := List.mem_map_of_mem (f:=Cut.addr) mc
  rw [←a.cuts_on b d] at m
  obtain ⟨z,mz,addr⟩ := List.mem_map.mp m
  have tagged {p q : TaggedPoint} (same : ∀ j : Fin 10, j.val < 3 → cutPointRow p j = cutPointRow q j) :
      p = q := by
    cases p
    cases q
    have fst := Word.scalar.inj (same 0 (by decide))
    have snd := Word.scalar.inj (same 1 (by decide))
    have tag := Tag.code_injective (Nat.cast_injective (R:=ℝ) (Word.scalar.inj (same 2 (by decide))))
    congr
    exact Prod.ext fst snd
  have equal (side : Bool) :
      (if side then z.right.point else z.left.point) =
        (if side then c.right.point else c.left.point) := by
    obtain ⟨_,i,_,lk,p,read,saved⟩ := a.read_tip mz side
    obtain ⟨_,j,_,lk',p',read',saved'⟩ := b.read_tip mc side
    rw [addr] at lk
    obtain rfl := Option.some.inj (lk.symm.trans lk')
    obtain rfl := Word.ptr.inj (p.symm.trans p')
    obtain rfl := Option.some.inj (read.symm.trans read')
    exact tagged fun n hn => (saved n hn).symm.trans (saved' n hn)
  exact ⟨_,mz,equal false,equal true⟩

end HistoricalLayout

/-- At an exposed point clipped by this cut, each adjacent vertex must
also lie above the cut unless the defining point on that side is live.
This test involves no packet, future state, register or heap witness. -/
def CoveredEnds (I : Inputs) (K : Finset Point) (d : Bool) (c : Cut) : Prop :=
  ∀ p ∈ I.visible, Tie.leader I K p = d →
    ∀ pre lo hi tail, source I K d = pre ++ lo :: real K d p :: hi :: tail →
    ∀ᶠ τ in levels, CutList.Above τ c (real K d p) →
      (c.left.point ∈ source I K d ∨ CutList.Above τ c lo) ∧
      (c.right.point ∈ source I K d ∨ CutList.Above τ c hi)

structure Historical (x : Data) (I : Inputs) (K : Finset Point) : Prop where
  history : ∀ d, HistoricalTips x I K d
  ends : ∀ d, ∀ c ∈ x.cuts d, CoveredEnds I K d c

theorem Historical.of_chords (logical : Logical x I K u) (chords : ∀ d, Chords x d) :
    Historical x I K where
  history d := historical_of_chords (chords d)
  ends d c mc := by
    intro p _ _ pre lo hi tail _
    filter_upwards with τ
    intro _
    obtain ⟨left,right⟩ := chords d c mc
    rw [logical.sources] at left right
    exact ⟨.inl left,.inl right⟩

theorem Historical.transfer (data : Historical x I K)
    (a : HistoricalLayout x root I K u h) (b : HistoricalLayout y root I K u h) :
    Historical y I K where
  history d := by
    apply (data.history d).renew ((b.logical.sources _).trans (a.logical.sources _).symm)
    intro c mc q mq
    obtain ⟨z,mz,west,east⟩ := a.cut_fields b mc
    exact .inr ⟨z,mz,by rwa [west,east]⟩
  ends d c mc := by
    obtain ⟨z,mz,west,east⟩ := a.cut_fields b mc
    have prev := data.ends _ z mz
    simpa only [CoveredEnds,CutList.Above,Cut.symbolic,west,east] using prev


section
open SpineCore.Init.Ends DisjointCoreCreate.Bridge

variable {b flip : Bool} {p : Point} {xs : List Point} {f owned ext : Heap}
  {s : ArchivePath.State} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)}
  {l r : List ℕ} {vs : List Loc}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b flip a lo hi xs vs)

include post in
theorem CoveredEnds.neighbors {c : Cut} (covered : CoveredEnds I K b c) (mc : c ∈ x.cuts b)
    (edit : PerturbedEdit I K b p xs J G flip) (hit : a.pivot.shortcut = some c.addr) :
    (lo.shortcut = some c.addr ∨ lo.point = c.left.point) ∧
    (hi.shortcut = some c.addr ∨ hi.point = c.right.point) := by
  obtain ⟨pre,tail,span⟩ := post.near.span
  have west : Consecutive (x.lane b) lo a.pivot := ⟨pre,_,span⟩
  have east : Consecutive (x.lane b) a.pivot hi := ⟨pre ++ [lo],tail,by simp [span]⟩
  have tagged : source I K b = pre.map Loc.point ++ lo.point :: real K b p :: hi.point ::
      tail.map Loc.point := by
    rw [←post.logical.sources,span,List.map_append,List.map_cons,List.map_cons,List.map_cons,
      post.point edit]
  have near := covered p edit.pivot.1 edit.pivot.2.1 _ _ _ _ tagged
  obtain ⟨τ,⟨pad,cert,_⟩,boundary⟩ := (post.logical.geometry.and near).exists
  have dir := cert.directions b
  rw [←post.point edit] at boundary
  have marked := (dir.owners a.pivot west.mem.2 c mc).mp hit
  obtain ⟨l,r,br,_⟩ := post.exterior.cuts b c mc
  have interval := owner_iff dir.bare pad.legal mc br
  obtain ⟨okL,okR⟩ := boundary marked
  constructor
  · rcases okL with present|above
    · by_cases owned : lo.shortcut = some c.addr
      · exact .inl owned
      have eq := enter_guard dir pad.legal west
        ⟨fun e => owned (e.trans hit),hit⟩ br.left interval
      exact .inr (by rw [eq];exact br.leftTip (by rwa [post.logical.sources]))
    exact .inl ((dir.owners _ west.mem.1 _ mc).mpr above)
  rcases okR with present|above
  · by_cases owned : hi.shortcut = some c.addr
    · exact .inl owned
    have eq := leave_guard dir pad.legal east
      ⟨fun e => owned (e.symm.trans hit),hit⟩ br.right interval
    exact .inr (by rw [eq];exact br.rightTip (by rwa [post.logical.sources]))
  exact .inl ((dir.owners _ east.mem.2 _ mc).mpr above)

include post out in
/-- The test is made on the old state, before the operation is known.
Only cuts surviving this actual splice can require the neighbor fact. -/
theorem Historical.guard_rows (data : Historical x I K)
    (edit : PerturbedEdit I K b p xs J G flip) (pts : vs.map Loc.point = packet flip b xs) :
    GuardRows y (repaired ext lo a.pivot hi vs) := by
  apply out.interior_guard_rows post edit pts (data.history b)
  intro c mc owner
  obtain ⟨z,mz,addr,left,right⟩ := out.cuts b c mc
  have old := (CutList.retained_mem.mp mz).1
  rw [addr,left,right]
  exact (data.ends b z old).neighbors post old edit (owner.trans (congrArg some addr))

theorem Historical.guarded (data : Historical x I K)
    (layout : HistoricalLayout x root I K u h) : Guarded root I K u h := by
  intro b p xs J G flip edit _ f s owned ext y a lo hi rows l r z vs post model pts _
  have now : HistoricalLayout y root I K u h := ⟨post.full (.of_physical layout.physical layout.header),post.logical,post.header⟩
  exact model.adjusted_history post edit pts ((data.transfer layout now).history b)

theorem Historical.ready (data : Historical x I K)
    (layout : HistoricalLayout x root I K u h) (rep : SpineCoreRep D root I K u k h) :
    Ready D root I K u k h :=
  ⟨rep,data.guarded layout⟩

end


/-- Renewal either defines a new chord from current vertices or keeps
a previous cut. Only the latter case needs a check of exposed boundaries. -/
def Renewal (before after : Data) (J : Inputs) (G : Finset Point) : Prop :=
  ∀ d, ∀ c ∈ after.cuts d,
    (c.left.point ∈ source J G d ∧ c.right.point ∈ source J G d) ∨
    ∃ z ∈ before.cuts d, c.left.point = z.left.point ∧ c.right.point = z.right.point ∧
      CoveredEnds J G d z

section
variable {b flip : Bool} {p : Point} {xs : List Point} {f owned ext : Heap}
  {s : ArchivePath.State} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)}
  {l r : List ℕ} {vs : List Loc} {z : Data} {u' : Name}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b flip a lo hi xs vs)

include post out in
/-- The new representation again supports every possible next edit.
The stale endpoint condition follows from shrinking, and new chords
cannot create an exposed gap. -/
theorem Historical.renew (data : Historical x I K)
    (edit : PerturbedEdit I K b p xs J G flip)
    (logical : Logical z J G u') (renewal : Renewal y z J G) :
    Historical z J G where
  history d := by
    have history := out.historical post (d:=d) edit (data.history d)
    apply history.renew ((logical.sources _).trans (out.src _).symm)
    intro c mc q mq
    rcases renewal d c mc with birth|⟨v,mv,left,right,_⟩
    · left
      rw [logical.sources]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mq
      rcases mq with rfl|rfl
      · exact birth.1
      exact birth.2
    exact .inr ⟨v,mv,by rwa [left,right] at mq⟩
  ends d c mc := by
    rcases renewal d c mc with birth|⟨v,_,left,right,covered⟩
    · intro q _ _ pre l r tail _
      filter_upwards with τ
      exact fun _ => ⟨.inl birth.1,.inl birth.2⟩
    simpa only [CoveredEnds,CutList.Above,Cut.symbolic,left,right] using covered

end

/-- To check a retained shortcut after an edit it suffices to test new
triples of neighbors and sides that lost a defining endpoint. All other
sides inherit the test from a previously exposed occurrence. -/
def InheritedOrChecked (I J : Inputs) (K G : Finset Point) (d : Bool) (c : Cut) : Prop :=
  ∀ p ∈ J.visible, Tie.leader J G p = d →
    ∀ pre lo hi tail, source J G d = pre ++ lo :: real G d p :: hi :: tail →
      (p ∈ I.visible ∧ Tie.leader I K p = d ∧ real K d p = real G d p ∧
        (∃ before after, source I K d = before ++ lo :: real K d p :: hi :: after) ∧
        (c.left.point ∈ source I K d → c.left.point ∈ source J G d) ∧
        (c.right.point ∈ source I K d → c.right.point ∈ source J G d)) ∨
      (∀ᶠ τ in levels, CutList.Above τ c (real G d p) →
        (c.left.point ∈ source J G d ∨ CutList.Above τ c lo) ∧
        (c.right.point ∈ source J G d ∨ CutList.Above τ c hi))

theorem CoveredEnds.inherit_checks {c : Cut} (prev : CoveredEnds I K d c)
    (checks : InheritedOrChecked I J K G d c) : CoveredEnds J G d c := by
  intro p visible leader pre lo hi tail span
  rcases checks p visible leader pre lo hi tail span with
    ⟨vis,win,same,⟨before,after,old⟩,l,r⟩|checked
  · filter_upwards [prev p vis win before lo hi after old] with τ guard
    rw [same] at guard
    intro above
    exact ⟨(guard above).1.imp_left l,(guard above).2.imp_left r⟩
  exact checked


theorem guarded_with_chords (layout : HistoricalLayout x root I K u h)
    (chords : ∀ d, Chords x d) : Guarded root I K u h :=
  (Historical.of_chords layout.logical chords).guarded layout

section
variable {b flip : Bool} {p : Point} {xs : List Point} {f owned ext : Heap}
  {s : ArchivePath.State} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)}
  {l r : List ℕ} {vs : List Loc} {z : Data} {u' : Name}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b flip a lo hi xs vs)

include out in
theorem Historical.renewal_of_checks (data : Historical x I K)
    (checks : ∀ d, ∀ c ∈ z.cuts d,
      (c.left.point ∈ source J G d ∧ c.right.point ∈ source J G d) ∨
      ∃ v ∈ y.cuts d, c.left.point = v.left.point ∧ c.right.point = v.right.point ∧
        InheritedOrChecked I J K G d v) : Renewal y z J G := by
  intro d c mc
  rcases checks d c mc with birth|⟨v,mv,l,r,checked⟩
  · exact .inl birth
  obtain ⟨w,mw,_,left,right⟩ := out.cuts d v mv
  have old := data.ends _ w (CutList.retained_mem.mp mw).1
  have prev : CoveredEnds I K d v := by
    simpa only [CoveredEnds,CutList.Above,Cut.symbolic,left,right] using old
  exact .inr ⟨v,mv,l,r,prev.inherit_checks checked⟩

include post out in
theorem Historical.ready_after {h' : Heap} (data : Historical x I K)
    (edit : PerturbedEdit I K b p xs J G flip)
    (layout : HistoricalLayout z root J G u' h') (rep : SpineCoreRep D root J G u' k h')
    (renewal : Renewal y z J G) : Ready D root J G u' k h' :=
  (data.renew post out edit layout.logical renewal).ready layout rep

end

end DCH.Unified.Merger.PhysMergerFinal
