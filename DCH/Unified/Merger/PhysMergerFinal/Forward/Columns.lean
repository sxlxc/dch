module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Length
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule

open Cursor (along)
open Direct
variable {v q v' q' : Loc} {ys : List Loc}


def columns (ys : List Loc) (τ : Params) (a b : Loc) :=
  ys.filter fun z => decide (Ribbon.Exposed ys z ∧
    (a.eval τ).1 ≤ (z.eval τ).1 ∧ (z.eval τ).1 ≤ (b.eval τ).1)

theorem mem_columns : v ∈ columns ys τ a b ↔ v ∈ ys ∧ Ribbon.Exposed ys v ∧
    (a.eval τ).1 ≤ (v.eval τ).1 ∧ (v.eval τ).1 ≤ (b.eval τ).1 := by
  simp [columns]

theorem ordered (lane : LaneAccess x sd h τ T) (a b : Loc) :
    (columns (x.lane sd) τ a b).Pairwise (fun u v => (u.eval τ).1 < (v.eval τ).1) :=
  (increasing lane).filter _

theorem consecutive (lane : LaneAccess x sd h τ T) {pre post : List Loc}
    (eq : columns (x.lane sd) τ a b = pre ++ v :: q :: post) : Ribbon.Arrow x sd τ false v q := by
  have ord := ordered lane a b
  have mv := mem_columns.mp (by rw [eq];simp : v ∈ columns (x.lane sd) τ a b)
  have mq := mem_columns.mp (by rw [eq];simp : q ∈ columns (x.lane sd) τ a b)
  rw [eq] at ord
  have ⟨_,rest,cross⟩ := List.pairwise_append.mp ord
  obtain ⟨left,right⟩ := List.pairwise_cons.mp rest
  refine ⟨mv.1,mq.1,mv.2.1,mq.2.1,left _ List.mem_cons_self,?_⟩
  intro y my cl lo
  apply le_of_not_gt
  intro hi
  have m : y ∈ columns (x.lane sd) τ a b := mem_columns.mpr
    ⟨my,cl,mv.2.2.1.trans lo.le,hi.le.trans mq.2.2.2⟩
  change (y.eval τ).1 < (q.eval τ).1 at hi
  change (v.eval τ).1 < (y.eval τ).1 at lo
  rw [eq] at m
  rcases List.mem_append.mp m with m|m
  · exact lo.asymm (cross _ m _ List.mem_cons_self)
  rcases List.mem_cons.mp m with rfl | m
  · exact lo.false
  rcases List.mem_cons.mp m with rfl | m
  · exact hi.false
  exact hi.asymm ((List.pairwise_cons.mp right).1 _ m)

theorem forward_edge (surf : Ribbon.Surface x sd h τ T H) (inj : Unique (x.lane sd))
    (arr : Ribbon.Arrow x sd τ false a b) : Build.ForwardEdge h a b := by
  obtain ⟨ra,rd,mark⟩ := surf.read arr.left arr.lo
  have toNext (pair : Ribbon.Pair (x.lane sd) false a b) : ra 1 = .ptr b.addr := by
    obtain ⟨pre,post,eq⟩ := pair
    obtain ⟨_,lk,hn,_⟩ := surf.lane.pin.links pre a (b::post) eq
    obtain rfl := Option.some.inj (rd.symm.trans lk)
    exact hn
  refine ⟨ra,rd,?_⟩
  cases own : a.shortcut with
  | none =>
    rw [own] at mark
    exact .inl ⟨mark,toNext (arr.clear surf own)⟩
  | some i =>
    obtain ⟨k,mk,rfl⟩ := surf.lane.pin.owner _ arr.left _ own
    obtain ⟨l,u,w,r,run⟩ := surf.run false mk
    obtain ⟨_,rc,_,right⟩ := run.row
    obtain ⟨_,lk,_,_,_,back⟩ := surf.lane.cache _ run.last.mem.2
    have pair := run.last
    obtain ⟨pre,post,eq⟩ := pair
    obtain ⟨_,rr,_,_,p,_⟩ := surf.lane.pin.links (pre ++ [w]) r post (by simpa using eq)
    have prev : DisjointCoreTwoPhase.Direct.last (pre ++ [w]) = .ptr w.addr := by
      simp [DisjointCoreTwoPhase.Direct.last,optPtr]
    rw [own] at mark
    refine .inr ⟨k.addr,_,r.cache,_,r.addr,_,w.addr,mark,rc,right,lk,back,rr,p.trans prev,?_⟩
    rcases arr.advance surf own run with ⟨rfl,rfl⟩|⟨ne,rfl⟩
    · exact .inl ⟨rfl,toNext run.last⟩
    exact .inr ⟨fun h => ne (inj arr.left arr.right h.symm),rfl⟩

theorem corridor (surf : Ribbon.Surface x sd h τ T H)
    (inj : Unique (x.lane sd)) (a b : Loc) : Corridor x sd h τ (columns (x.lane sd) τ a b) := by
  have lane := surf.lane
  have sub : columns (x.lane sd) τ a b ⊆ x.lane sd := fun _ m => (mem_columns.mp m).1
  refine ⟨⟨?_,fun _ _ _ _ eq => forward_edge surf inj (consecutive lane eq)⟩,sub,ordered lane a b,?_⟩
  · rw [List.nodup_map_iff_inj_on]
    · exact fun _ m _ n eq => inj (sub m) (sub n) eq
    · exact (ordered lane a b).imp fun lt eq => lt.ne (congrArg (fun z : Loc => (z.eval τ).1) eq)
  intro w eq
  apply surf.gap_of_arrow
  apply consecutive lane (a:=a) (b:=b) (pre:=w.before) (post:=w.after_)
  simp [←eq,ColumnRay.Window.all,ColumnRay.Window.left,ColumnRay.Window.right]

theorem bounds (lane : LaneAccess x sd h τ T) (ma : a ∈ x.lane sd) (mb : b ∈ x.lane sd)
    (ca : Ribbon.Exposed (x.lane sd) a) (cb : Ribbon.Exposed (x.lane sd) b) (le : (a.eval τ).1 ≤ (b.eval τ).1) :
    ∃ pre, columns (x.lane sd) τ a b = pre ++ [b] ∧ Build.first pre b = a := by
  have mema : a ∈ columns (x.lane sd) τ a b := mem_columns.mpr ⟨ma,ca,le_rfl,le⟩
  have memb : b ∈ columns (x.lane sd) τ a b := mem_columns.mpr ⟨mb,cb,le,le_rfl⟩
  have ord := ordered lane a b
  obtain ⟨pre,post,eq⟩ := List.append_of_mem memb
  rw [eq] at ord mema
  have nil : post = [] := by
    cases post with
    | nil => rfl
    | cons u post =>
      have gt := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 u List.mem_cons_self
      exact (gt.not_ge (mem_columns.mp (by rw [eq];simp : u ∈ columns (x.lane sd) τ a b)).2.2.2).elim
  subst post
  refine ⟨_,eq,?_⟩
  cases pre with
  | nil => exact (List.mem_singleton.mp mema).symm
  | cons v pre =>
    change v = a
    rcases List.mem_cons.mp mema with rfl|m
    · rfl
    have lt := (List.pairwise_cons.mp ord).1 a m
    exact (lt.not_ge (mem_columns.mp (by rw [eq];simp : v ∈ columns (x.lane sd) τ a b)).2.2.1).elim

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
