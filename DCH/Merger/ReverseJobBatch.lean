module

public import DCH.Merger.ReverseJobOrder
import Mathlib.Tactic

/-! Charging a batch includes its queue entries as well as all the windows they initiate. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish CreateShortcuts Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ReverseJobs

variable {V : Finset Point} {K : Finset Shortcut} {source : CandidateTable V} {tab : CandidateTable T}
  {p q r : SiteEnd T S K} {s : HeldSites tab p q} {n t time : ℕ} {x : ℝ}
  {v : SpliceView} {d : Bool}
local notation "R" => discretize S K
local notation "D" => UpperChain R
local notation "End" => SiteEnd T S K
local notation "Old" => SiteEnd V S K
local notation "Y" => EdgeEquality T S K
local notation "Y₀" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "U" => PointCertificate T S K
local notation "Inv" => StoredBand T S K
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

variable {table : CandidateTable S} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {block : HeldSegment S K tab}
  {blocks : List (HeldSegment S K tab)} {js : List Job}

structure Batch (blocks : List Block) (js : List Job) (setup credit : ℕ) : Prop where
  run : Queue blocks js setup
  paid : total D js setup ≤ 800*credit

theorem Batch.one (e : Entry block) (bill : portion e.cells ≤ n) :
    Batch [block] [e.make.ret] e.make.time n := by
  refine ⟨.cons e .nil,?_⟩
  have := e.cost
  simp only [total,visits,List.map_singleton,List.sum_singleton]
  omega

theorem Batch.more (a : Batch blocks js t n) {k : ℕ} (larger : n≤k) : Batch blocks js t k :=
  ⟨a.run,a.paid.trans (Nat.mul_le_mul_left _ larger)⟩

theorem Batch.append {bs : List Block} {ys : List Job} {k m : ℕ} (front : Batch blocks js t n)
    (tail : Batch bs ys k m) : Batch (blocks++bs) (js++ys) (t+k) (n+m) := by
  refine ⟨front.run.append tail.run,?_⟩
  have a := front.paid
  have b := tail.paid
  simp only [total,visits,List.map_append,List.sum_append] at a b ⊢
  omega

def Covered (blocks : List Block) (js : List Job) :=
  ∀b∈blocks,∃j∈js,j.lo=b.a.point.1 ∧ j.hi=b.b.point.1

def whole (b : Block) {x : ℝ} (cur : Cursor D x) (key : b.a.point.1=x) : Entry b where
  first := .equality b.a
  last := .equality b.b
  cells := b.cells
  slice := ⟨.done _,.done _,by rw [stop];rfl⟩
  at_ := x
  cur := cur
  pos := key ▸ ⟨le_rfl,b.cells.order⟩

theorem Covered.cons (cov : Covered blocks js)
    {x : ℝ} (cur : Cursor D x) (key : block.a.point.1=x) :
    Covered (block::blocks) ((whole block cur key).make.ret::js) := by
  intro b mb
  rcases List.mem_cons.mp mb with rfl|m
  · exact ⟨_,List.mem_cons_self,rfl,rfl⟩
  obtain ⟨j,mj,lo,hi⟩ := cov b m
  exact ⟨j,.tail _ mj,lo,hi⟩

end ReverseJobs

end DCH.Merger
