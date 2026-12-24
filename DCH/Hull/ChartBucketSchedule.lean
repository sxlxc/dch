module

public import DCH.Hull.ChartBucketCatalog
import Mathlib.Tactic

/-! The physical report sequence and its concatenated edit schedule.
Locations depend only on the historical directory, which no write in
this phase changes. All new line registrations are read from the data
in the input stacks. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Stream
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic.RecordKeys (Row Key)
open Sentinels.Symbolic (Report editReal walk writeChunk powers)
open Batch (Edits atExtra Extras)
open Packet (chunkEdits ArcStack Visible Catalog Located ValidEdits)
open scoped Classical

variable {c : Config} {epoch : Epoch} {q : Rows 6} {fb : Row} {ticket : Point→ℕ} {η : ℝ}

def Input (c : Config) (q : Rows 6) (fb : Row) (ticket : Point→ℕ) : Word → List Report → Prop
  | w,[] => w=.nil
  | w,r::rs => ∃i row,w=.ptr i ∧ q.lookup i=some row ∧
    PairAt q fb c.tag (row 2) (row 3) (Key.named c.tag r.lo) (Key.named c.tag r.hi) ∧
    ArcStack c q fb ticket (row 1) r.arcs.reverse ∧ Input c q fb ticket (row 0) rs

def Available (c : Config) (epoch : Epoch) (ticket : Point→ℕ) (rs : List Report) :=
  ∀ᶠ η in PositiveLimit,∃w : Catalog c epoch η,∀r∈rs,Nonempty (Visible w ticket r)

def schedule (c : Config) (epoch : Epoch) (ticket : Point→ℕ) (rs : List Report) :=
  rs.flatMap (chunkEdits c epoch ticket)

def count (rs : List Report) := (rs.flatMap Sentinels.Symbolic.Report.arcs).length
def searches (N : ℕ) (c : Config) (epoch : Epoch) (rs : List Report) :=
  (rs.map (fun r => Locate.clock N c epoch r.lo r.hi)).sum

theorem located (c : Config) (epoch : Epoch) (rs : List Report) :
    ∀ᶠ η in PositiveLimit,∀r∈rs,Located c epoch η r := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    filter_upwards [Packet.located c epoch r,ih] with η h hs
    exact List.forall_mem_cons.mpr ⟨h,hs⟩

theorem valid_append {p : Catalog c epoch η} {xs ys}
    (a : ValidEdits p xs) (b : ValidEdits p ys) : ValidEdits p (xs++ys) := by
  constructor <;> intro e he <;> rw [List.map_append] at he
  · exact (List.mem_append.mp he).elim (a.enrolled e) (b.enrolled e)
  · exact (List.mem_append.mp he).elim (a.good e) (b.good e)
  · exact (List.mem_append.mp he).elim (a.rows e) (b.rows e)

theorem valid {p : Catalog c epoch η} {rs w} (visible : ∀r∈rs,Nonempty (Visible p ticket r))
    (stack : Input c q fb ticket w rs) (found : ∀r∈rs,Located c epoch η r) :
    ValidEdits p (schedule c epoch ticket rs) ∧ (schedule c epoch ticket rs).length=count rs := by
  induction rs generalizing w with
  | nil => exact ⟨⟨by simp [schedule],by simp [schedule],by simp [schedule]⟩,rfl⟩
  | cons r rs ih =>
    obtain ⟨i,row,_,_,_,arcs,tail⟩ := stack
    obtain ⟨first,u,eq⟩ := Packet.chunk_valid (visible r List.mem_cons_self).some arcs (found r List.mem_cons_self)
    obtain ⟨rest,sz⟩ := ih (fun x hx => visible x (.tail _ hx)) tail (fun x hx => found x (.tail _ hx))
    refine ⟨valid_append first rest,?_⟩
    change (chunkEdits c epoch ticket r++schedule c epoch ticket rs).length=_
    rw [List.length_append,sz,chunkEdits,eq,Packet.edits,Sentinels.Symbolic.blockEdits,List.length_map]
    simp [count]

theorem Available.spec {rs w} (a : Available c epoch ticket rs) (stack : Input c q fb ticket w rs) :
    Batch.Publication c epoch (schedule c epoch ticket rs) ∧
      (schedule c epoch ticket rs).length=count rs ∧ Batch.Injective c := by
  have current : Packet.Current c epoch := a.mono (fun _ h => ⟨h.choose⟩)
  have all_ : ∀ᶠ η in PositiveLimit,Nonempty (Batch.Window c epoch (schedule c epoch ticket rs) η) ∧
      (schedule c epoch ticket rs).length=count rs := by
    filter_upwards [a,located c epoch rs] with η vis loc
    obtain ⟨p,h⟩ := vis
    obtain ⟨ok,eq⟩ := valid h stack loc
    exact ⟨⟨ok.window⟩,eq⟩
  exact ⟨all_.mono (fun _ h => h.1),all_.exists.choose_spec.2,current.injective⟩

theorem result_append (c : Config) (epoch : Epoch) (xs ys : Edits) :
    Batch.result c epoch (xs++ys)=Batch.result c (Batch.result c epoch xs) ys := by
  induction xs generalizing epoch with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    exact ih (Write.result c epoch i d)

theorem safe_split (c : Config) (epoch : Epoch) (xs ys : Edits)
    (safe : Batch.Safe c epoch (xs++ys)) :
    Batch.Safe c epoch xs ∧ Batch.Safe c (Batch.result c epoch xs) ys := by
  induction xs generalizing epoch with
  | nil => exact ⟨trivial,safe⟩
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    obtain ⟨bound,rest⟩ := safe
    obtain ⟨one,two⟩ := ih _ rest
    exact ⟨⟨bound,one⟩,two⟩

theorem price_append (N : ℕ) (c : Config) (epoch : Epoch) (xs ys : Edits) :
    Batch.price N c epoch (xs++ys)=Batch.price N c epoch xs+Batch.price N c (Batch.result c epoch xs) ys := by
  induction xs generalizing epoch with
  | nil =>
    have eq : Batch.price N c epoch []=0 := by simp [Batch.price,Batch.failures]
    rw [eq,zero_add];rfl
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    rw [List.cons_append,Batch.price_cons,Batch.price_cons,ih,←Nat.add_assoc _ (Batch.price N c (Write.result c epoch i d) xs)]
    rfl

theorem schedule_after (c : Config) (epoch : Epoch) (ticket : Point→ℕ) (xs : Edits) (rs : List Report) :
    schedule c (Batch.result c epoch xs) ticket rs=schedule c epoch ticket rs := by
  have loc (r : Report) : chunkEdits c (Batch.result c epoch xs) ticket r=chunkEdits c epoch ticket r := by
    unfold chunkEdits Locate.destination Locate.location Sentinels.Symbolic.location
    rw [Buckets.Payload.tree]
  exact congrArg (fun f => rs.flatMap f) (funext loc)

theorem searches_after (N : ℕ) (c : Config) (epoch : Epoch) (xs : Edits) (rs : List Report) :
    searches N c (Batch.result c epoch xs) rs=searches N c epoch rs := by
  unfold searches Locate.clock Locate.location Sentinels.Symbolic.location
  rw [Buckets.Payload.tree]

theorem state (c : Config) (epoch : Epoch) (ticket : Point→ℕ) (rs : List Report) :
    Batch.result c epoch (schedule c epoch ticket rs)=
      (walk (writeChunk baseHeap.toVerticalHeap c.point (powers c.tag) ticket) epoch rs).ret.data := by
  induction rs generalizing epoch with
  | nil => rfl
  | cons r rs ih =>
    change Batch.result c epoch (chunkEdits c epoch ticket r++schedule c epoch ticket rs)=_
    rw [result_append,←schedule_after c epoch ticket (chunkEdits c epoch ticket r) rs,ih,Packet.chunk_state]
    rfl

end DCH.Primal.Physical.ChartIndex.Buckets.Stream
