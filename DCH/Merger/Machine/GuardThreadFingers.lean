module

public import DCH.Merger.Machine.GuardSeekGeometry
public import DCH.Merger.Machine.ShellIncidence
import Mathlib.Tactic

/-! Initialize fingers from source columns to the clipped certificate thread.
A directional incidence scan processes both streams once. Each source column
receives the closest weakly outward row, including a marker exactly at that
column, even when the input vertex lies above a shortcut. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.GuardSeek
open Set Overlay GuardIndex FingerTree.Code PointerMachine FingerTree.Code.Flow
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut}
local notation "End" => SiteEnd S V G
local notation "R" => Row S V G
local notation "C" => PointCertificate S V G
local notation "E" => EdgeEquality S V G

/-- One persistent directional archive, independent of the edited vertex. -/
structure Archive (d : Bool) (Q : Finset C) (X : Finset E) (rows : List R) : Prop where
  sorted : rows.Pairwise (fun a b => key d b.column < key d a.column)
  columns : ∀ r∈rows, (∃ p∈UpperChain (discretize V G), p.1=r.column) ∨ ∃ p∈fields Q X, p.1=r.column
  handles : ∀ r∈rows, ∀ p, r.guard=some p → p∈ends Q X ∧ (face d p).1=r.column
  covers : ∀ p∈ends Q X, ∃ r∈rows,r.column=(face d p).1 ∧ r.guard.isSome

abbrev slot (d : Bool) (r : R) : Incidence.Cell := (r.addr,key d r.column)

def outward (d : Bool) (rows : List R) (x : ℝ) : List R :=
  rows.filter fun r => decide (key d r.column≤key d x)

theorem Archive.indexed {d Q X rows} (a : Archive (S:=S) (V:=V) (G:=G) d Q X rows) (x : ℝ) :
    Indexed d Q X (outward d rows x) x := by
  refine ⟨a.sorted.filter _,fun r m => of_decide_eq_true (List.mem_filter.mp m).2,
    fun r m => a.columns r (List.mem_filter.mp m).1,fun r m => a.handles r (List.mem_filter.mp m).1,?_⟩
  intro p hp le
  obtain ⟨r,hm,col,marked⟩ := a.covers p hp
  exact ⟨r,List.mem_filter.mpr ⟨hm,decide_eq_true (col ▸ le)⟩,col,marked⟩

theorem Thread.restrict_outward {rows : List R} {h d loc} (chain : Thread h d loc rows) (x : ℝ)
    (sorted : rows.Pairwise fun a b => key d b.column<key d a.column) :
    Thread h d loc (outward d rows x) := by
  induction rows with
  | nil => trivial
  | cons a rows ih =>
    by_cases le : key d a.column≤key d x
    · have all_ : ∀ b∈a::rows,key d b.column≤key d x := by
        intro b hm
        rcases List.mem_cons.mp hm with rfl|m
        · exact le
        · exact ((List.pairwise_cons.mp sorted).1 b m).le.trans le
      have eq : outward d (a::rows) x=a::rows := List.filter_eq_self.mpr (fun b m => decide_eq_true (all_ b m))
      rwa [eq]
    · simpa [outward,le] using ih chain.2.2 (List.pairwise_cons.mp sorted).2

/-- The pointer written by the ascending scan is the physical head of the
weakly outward suffix in the opposite traversal. -/
theorem bracket_head (d : Bool) (rows : List R) (x : ℝ)
    (sorted : rows.Pairwise fun a b => key d b.column<key d a.column) :
    (Incidence.bracket .nil (key d x) (rows.reverse.map (slot d))).1=head (outward d rows x) := by
  have inc : (rows.reverse.map (slot d)).Pairwise (fun a b => a.2≤b.2) :=
    List.pairwise_map.mpr (List.pairwise_reverse.mpr (sorted.imp (fun lt => lt.le)))
  obtain ⟨L,U,eq,lo,hi,br⟩ := Incidence.bracket_partition .nil (key d x) _ inc
  have selected : ((rows.reverse.map (slot d)).filter fun r => decide (r.2≤key d x))=L := by
    rw [eq,List.filter_append,List.filter_eq_self.mpr (fun r m => decide_eq_true (lo r m)),
      List.filter_eq_nil_iff.mpr (fun r m => by simp [(hi r m).not_ge]),List.append_nil]
  have same : (outward d rows x).reverse.map (slot d)=L := by
    simpa [outward,List.filter_map,List.filter_reverse,Function.comp_def] using selected
  rw [br,←same,List.getLast?_map,List.getLast?_reverse]
  cases outward d rows x <;> rfl

def Fingers (h : Storage) (d : Bool) (rows : List R) (src : List Incidence.Cell) : Prop :=
  ∀ a∈src, FingerTree.Code.read h a.1 2 = some (head (outward d rows (key d a.2)))

/-- The source-side incidence rows store their signed horizontal coordinate
in field zero. The clipped archive supplies its links in ascending signed
order for construction, and in outward order for subsequent queries. -/
theorem initialize_fingers {d : Bool} {Q : Finset C} {X : Finset E} {rows : List R} (archive : Archive d Q X rows)
    (loc : End→ℕ) (m : Memory) (points : List Incidence.Cell)
    (unique : (points.map Prod.fst).Nodup) (sorted : points.Pairwise (fun a b => a.2≤b.2))
    (src : Incidence.Stream m.heap points)
    (vertices : ShellIncidence.Vertices d m.heap (rows.reverse.map (slot d)))
    (chain : Thread m.heap d loc rows) (private_ : ∀ r∈rows,r.addr∉points.map Prod.fst)
    (pr : m.regs 0=Incidence.head points) (rs : m.regs 1=Incidence.head (rows.reverse.map (slot d)))
    (prev : m.regs 2=.nil) (null : m.regs 3=.nil) :
    ∃ n : Memory, ∃ c : (machine (ShellIncidence.bytecode d)).Call (ShellIncidence.At d 0 m) (ShellIncidence.At d 5 n),
      c.time≤12*(points.length+rows.length)+1 ∧ c.space≤m.heap.keys.card ∧ n.heap.keys=m.heap.keys ∧
      Incidence.Frame m.heap n.heap points ∧ Fingers n.heap d rows points ∧ Thread n.heap d loc rows := by
  obtain ⟨n,c,time,space,keys,frame,written⟩ := ShellIncidence.initialize_links points _ m unique src vertices pr rs prev null sorted
  refine ⟨n,c,by simpa using time,space,keys,frame,?_,?_⟩
  · intro a m
    have w := (written _ m).1
    have invol : key d (key d a.2)=a.2 := by cases d <;> simp [key]
    rw [←invol] at w
    exact w.trans (congrArg some (bracket_head d rows (key d a.2) archive.sorted))
  · clear archive written vertices rs time
    induction rows with
    | nil => trivial
    | cons a rows ih =>
      exact ⟨(frame _ _ (.inl (private_ a List.mem_cons_self))).trans chain.1,
        (frame _ _ (.inl (private_ a List.mem_cons_self))).trans chain.2.1,
        ih chain.2.2 (fun b hb => private_ b (.tail _ hb))⟩

end DCH.Merger.Physical.GuardSeek
