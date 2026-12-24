module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Push
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseAim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion
open DCH.Unified.JoinDelete Cleanup

open Refine MergerCharges
open FingerTree24Mut (Step)

open SymbolicApply

variable {f g u o base h : Heap} {i a n : ℕ} {r : Row}
    {ptr stop next : Word} {s t : State} {low mid up : ℝ}
    {x : Data} {sd : Bool} {T : Finset Point} {H : Finset Shortcut} {τ : Params}
    {w : Loc} {loc : Point → Loc} {vs : List Loc} {z : Point}

structure MapAt (x : Data) (sd : Bool) (τ : Params) (T : Finset Point) (H : Finset Shortcut)
    (f : Heap) (loc : Point → Loc) : Prop where
  path : Wing.Path true T H τ f loc
  inv : ∀ v ∈ x.lane (!sd), loc (v.eval τ) = v
  signs : ∀ v ∈ x.lane sd, ∀ z ∈ ClippedChain T H, Exact.XSign true (Exact.point v) τ (loc z)
  cache : ∀ v ∈ x.lane sd, Access.Cache f v

def Tight (T : Finset Point) (H : Finset Shortcut) (z : Point) (p : ℝ) :=
  z ∈ ClippedChain T H ∧ z.1 ≤ p ∧
    ∀ q ∈ UpperChain (discretize T H), z.1 < q.1 → p < q.1

abbrev volume (T : Finset Point) (H : Finset Shortcut) :=
  openColumns (UpperChain (discretize T H))

theorem tight_after (path : Wing.Path true T H τ f loc)
    (found : Wing.Found true T H τ loc w s) :
    ∃ z, Tight T H z (w.eval τ).1 ∧ bankRegs s 13 = .ptr (loc z).cache := by
  obtain ⟨l,r,edge,hit,p,_⟩ := found
  have left : ((loc l).eval τ).1 ≤ _ := hit.left
  have right : _ < ((loc r).eval τ).1 := hit.right
  rw [path.eval _ edge.1] at left
  rw [path.eval _ edge.2.1] at right
  refine ⟨l,⟨edge.1,left,?_⟩,p⟩
  intro q m lt
  exact right.trans_le (edge.2.2.2 q (by
    simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp m) lt)

theorem tight_price (tight : Tight T H z low) (p : ℝ) :
    volume T H z.1 p ≤ volume T H low p :=
  List.countP_mono_left fun q m h => by
    simp only [decide_eq_true_eq,Set.mem_Ioo] at h ⊢
    exact ⟨tight.2.2 _ m h.1,h.2⟩

def loadPoint : Step R_tp 10 := .seqList [
  .read (high 1) 2 (high 6), .read (high 1) 1 (high 1),
  .copy (high 6) (high 7), .copy (high 6) (high 8), .copy (high 6) (high 9)]

def visit : Machine := .seq (port 27) (loadPoint.toRoutine (port 27))
  (.seq (port 27) Wing.fromWest (push.toRoutine (port 27)))

def Fields (f : Heap) (v : Loc) (next : Word) :=
  ∃ row, f.lookup v.addr = some row ∧ row 1 = next ∧ row 2 = .ptr v.cache

theorem loadPoint_runs (read : Fields f w next) (tr : Track f base o s g n)
    (start : bankRegs s 1 = .ptr w.addr)
    (zero : bankRegs s 15 = .nil) (at_ : bankRegs s 12 = .ptr (loc z).cache) :
    ∃ v, (loadPoint.toRoutine (port 27)).Runs s v 9 s.size ∧ Track f base o v g n ∧
      Wing.At v w (loc z) ∧ bankRegs v 0 = bankRegs s 0 ∧ bankRegs v 1 = next ∧
      bankRegs v 2 = bankRegs s 2 := by
  obtain ⟨_,lk,go,ca⟩ := read
  obtain ⟨row,rd,eq,_⟩ := tr.safe.read lk
  have move : row 1 = next := (eq _ (by decide) (by decide)).trans go
  have cache : row 2 = .ptr w.cache := (eq _ (by decide) (by decide)).trans ca
  let p := Word.ptr w.cache
  let v := ((((s.put (high 6) p).put (high 1) next).put (high 7) p).put (high 8) p).put (high 9) p
  have ev : loadPoint.exec s = some v := by
    change s.reg (high 1) = _ at start
    simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide) [loadPoint,Step.seqList,Step.exec,Store.put,v,start,tr.inc _ _ rd,move,cache,p]
  have e (s : State) (k : Fin 32) : bankRegs s k = s.reg (high k) := rfl
  refine ⟨v,(Step.sound _ _ ev).1,tr.move rfl ?_,?_⟩
  · simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide) [e,v,Store.put]
  change s.reg (high 15) = _ at zero
  change s.reg (high 12) = _ at at_
  simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide)
    [Wing.At,Exact.point,Exact.Query.loaded,v,e,Store.put,p,zero,at_]

def perPivot := 36 + 2*Wing.rate

theorem visit_runs (map : MapAt x sd τ T H f loc) (read : Fields f w next)
    (tr : Track f base o s g n) (start : bankRegs s 1 = .ptr w.addr)
    (zero : bankRegs s 15 = .nil) (at_ : bankRegs s 12 = .ptr (loc z).cache)
    (tight : Tight T H z low) (west : low ≤ (w.eval τ).1)
    (mem : w ∈ x.lane sd) (dom : InnerSpan (UpperChain T) (w.eval τ).1) :
    ∃ t h y, visit.Runs s t (perPivot-2+Wing.rate*volume T H low (w.eval τ).1) (s.size+1) ∧
      Track f base o t h (n+1) ∧ Retains x (!sd) τ T H f g h ∧ AtVertex x (!sd) τ T H h w ∧
      Tight T H y (w.eval τ).1 ∧ bankRegs t 12 = .ptr (loc y).cache ∧
      bankRegs t 0 = bankRegs s 0 ∧ bankRegs t 1 = next ∧ bankRegs t 2 = bankRegs s 2 ∧
      bankRegs t 15 = .nil := by
  obtain ⟨v,one,tv,cur,a,b,c⟩ := loadPoint_runs read tr start zero at_
  have path := tr.safe.path map.path
  have cache := map.cache w mem
  have ca := cache_tag (tr.safe.cache cache)
  have ready : (Exact.point w).ready g := ⟨ca,ca,ca,ca⟩
  obtain ⟨u,two,keep,found,_⟩ := Wing.fromWest_runs path ready (map.signs _ mem) dom
    tv.inc cur tight.1 (tight.2.1.trans west) (Wing.cursor_budget T H _ _)
  have tu : Track f base o u g n := tv.move keep.1 (keep.2 _ (by decide) (by decide))
  obtain ⟨t,h,three,⟨d,e,j,k,l⟩,tt,rt,atV⟩ :=
    record path map.inv found tu cache ((keep.2 _ (by decide) (by decide)).trans cur.2.2.1)
  obtain ⟨y,ty,pos⟩ := tight_after path found
  refine ⟨t,h,y,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)).mono ?_ ?_,
    tt,rt,atV,ty,l.trans pos,d.trans ((keep.2 _ (by decide) (by decide)).trans a),
    e.trans ((keep.2 _ (by decide) (by decide)).trans b),
    j.trans ((keep.2 _ (by decide) (by decide)).trans c),
    k.trans ((keep.2 _ (by decide) (by decide)).trans cur.2.1)⟩
  · have le := Nat.mul_le_mul_left Wing.rate (tight_price tight (w.eval τ).1)
    simp only [volume,perPivot,Nat.mul_add] at le ⊢
    omega
  have := one.output_size
  have := two.output_size
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
