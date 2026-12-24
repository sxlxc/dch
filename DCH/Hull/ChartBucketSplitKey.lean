module

public import DCH.Hull.ChartBucketSplitGeometry
import Mathlib.Tactic

/-! Convert the physical event-chain charge to the same weighted
event sum as the addressed-tree analysis. The native cascade never
iterates over an unrecorded page or scans a whole level. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic (Leaf)
open Sentinels.Symbolic.RecordKeys (Row NavigationCompare.clock)
open Packet (Catalog Current)
open Maintenance Kinetic BTree
open scoped Classical

variable {c : Config} {epoch : Epoch} {η : ℝ}

def Separated (p : Catalog c epoch η) :=
  (↑p.state.blocks : Set (Finset Point)).Pairwise Disjoint ∧
    PairSeparated (↑(p.state.blocks.biUnion id) : Set Point)

def weight (p : Catalog c epoch η) :=
  splitUnits (degree c.exponent) (chunkSize c.exponent) p.state.blocks.card
    (RootAddr p.state.shadow.endpoints.root)

def rate (N : ℕ) (c : Config) := unit N+148+2*BucketMemory.Native.charge (c.exponent^4)

theorem price_bound (N n i : ℕ) (c : Config) (enough : n≤ i) (pos : 1≤ i) :
    price N c n+10≤ i*rate N c := by
  unfold price homesCost rate
  have h := Nat.mul_le_mul_left (unit N+21+2*BucketMemory.Native.charge (c.exponent^4)) enough
  nlinarith only [h,pos]

theorem work_last (N : ℕ) (c : Config) (epoch : Epoch) (xs : List Event) (e : Event) :
    work N c epoch (xs++[e])=work N c epoch xs+
      (price N c ((applyAll c epoch xs).db.links.canonical.count e.old)+10) := by
  induction xs generalizing epoch with
  | nil => simp only [List.nil_append,work,show applyAll c epoch []=epoch from rfl];omega
  | cons a xs ih =>
    rw [List.cons_append,work,ih,work,←Nat.add_assoc]
    rfl

theorem suffix_cost (N : ℕ) (large : 256≤c.exponent) (epoch : Epoch) (x : Leaf) (xs : List Event) :
    ∀ᶠ η in PositiveLimit,∀p : Catalog c epoch η,Separated p →
      ∀pre,(changed c epoch x).events=pre++xs →
        work N c (staged c epoch x) xs.reverse ≤ 1+
          ((realEvents c η xs).map (weight p)).sum*rate N c := by
  induction xs with
  | nil => exact Eventually.of_forall fun _ _ _ _ _ => by simp [work,realEvents]
  | cons e xs ih =>
    filter_upwards [ih,projected_events large epoch x,projected c epoch xs] with η tail sequence update
    intro p sep pre seq
    let v := p.state
    let hp := Relabel.both baseHeap.toVerticalHeap v.order
    let ev := e.real c.tag η
    have chain : (Addressed.add (degree c.exponent) (x.value c.tag η) v.shadow.endpoints).ret.2=
        realEvents c η pre++ev::realEvents c η xs := by
      rw [←sequence p,seq];simp only [realEvents,List.map_append,List.map_cons];rfl
    obtain ⟨inj,src⟩ := geometry p
    have cap : (shadow p xs).links.canonical.count e.old≤weight p ev :=
      split_counts large hp v.decoder v.shadow.toState v.sound.tree v.domain v.sound.homes
        v.sound.store inj v.blocks v.parts src v.few sep.1 sep.2 _ _ _ _ chain
    have pos : 1≤weight p ev := by unfold weight splitUnits;omega
    have charge := price_bound N _ _ c cap pos
    have before := tail p sep (pre++[e]) (by simp [seq])
    have eq : (afterSplits c (staged c epoch x) xs).db=Relabel.buckets v.order (shadow p xs) := update p
    rw [List.reverse_cons,work_last,apply_reverse,eq]
    change _+((price N c ((shadow p xs).links.canonical.count e.old))+10) ≤
      1+((ev::realEvents c η xs).map (weight p)).sum*rate N c
    rw [List.map_cons,List.sum_cons,add_mul]
    omega

structure KeyDone (N : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) (q : Rows 6) (fb : Row)
    (w : Word) (s t : Batch.Mem) (m b : Fleet) (k : ℕ) : Prop where
  archive : Archive c t.heap b (inserted c epoch x) q fb
  step : c.step s.heap t.heap m b (inserted c epoch x).db
  stable : Stream.Stable c t.heap b (inserted c epoch x) fb w
  space : c.space t.heap b≤c.space s.heap m
  paid : ∀ᶠ η in PositiveLimit,∀p : Catalog c epoch η,Separated p →
    let es := (Addressed.add (degree c.exponent) (x.value c.tag η) p.state.shadow.endpoints).ret.2
    k+c.potential b (inserted c epoch x)≤c.potential m epoch+6+(es.map (weight p)).sum*rate N c

theorem key_runs {m q fb w} {N : ℕ} (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N) (large : 256≤c.exponent) (s : Batch.Mem)
    (x : Leaf) (logical : Current c epoch) (old : Archive c s.heap m (staged c epoch x) q fb)
    (ready : Stream.Stable c s.heap m (staged c epoch x) fb w)
    (events : Events c s.heap m fb (s.reg (Batch.upper 0)) (changed c epoch x).events.reverse) :
    ∃t b k,cascade.Runs s t k (c.space s.heap m+spare c) ∧ KeyDone N c epoch x q fb w s t m b k := by
  obtain ⟨t,b,k,run,done⟩ := cascade_runs limit s old _ events (safe large x logical)
  have out := done.archive
  have step := done.step
  have same : Stream.Stable c t.heap b (applyAll c (staged c epoch x)
      (changed c epoch x).events.reverse) fb w := stable ready step (tree ..)
  have paid := done.paid
  rw [inserted_eq] at out step same paid
  refine ⟨t,b,k,run,out,step,same,done.space,?_⟩
  filter_upwards [suffix_cost N large epoch x (changed c epoch x).events,
    projected_events large epoch x] with η prices sequence
  intro p sep
  have cap := prices p sep [] rfl
  rw [sequence p] at cap
  have start : c.potential m (staged c epoch x)=c.potential m epoch := rfl
  rw [start] at paid
  dsimp only
  omega

end DCH.Primal.Physical.ChartIndex.Buckets.Split
