module

public import DCH.Hull.ChartEpochTicketCollect
import Mathlib.Tactic

/-! Read and execute a publication from the protected footprint, retaining both the ownership and the potential bound. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)
theorem Isolated.transfer {keep : BlockImage j → Prop} (old : Isolated a idx cs s h c f B fb keep) (same : t.extra=s.extra) :
    Isolated a idx cs t h c f B fb keep := by
  obtain ⟨reg,cut,own,rest,hp,dis,arc,small,stable,queue⟩ := old
  refine ⟨?_,cut,own,rest,hp,dis,arc,small,?_,?_⟩ <;> rw [same] <;> assumption

set_option maxRecDepth 4096 in
theorem Isolated.packet {keep : BlockImage j → Prop} (old : Isolated a idx (.publish ids rs::cs) s h c f B fb keep)
    (eq : s.heap=h ∪ frame) :
    ∃i r own rest,
      let v := source s i r
      s.extra planter.cursor=.ptr i ∧ s.heap.lookup i=some r ∧
      decide (r 1=.nil)=Driver.kind (.publish ids rs) ∧
      h=own ∪ rest ∧ own.Disjoint rest ∧ (frozen c f own).keys ⊆ B.rows.keys ∧
      Archive c own f idx (frozen c f own) fb ∧
      Buckets.Packet.LineStack c (frozen c f own) (v.reg (high 3)) ids.reverse ∧
      Buckets.Stream.Input c (frozen c f own) fb a.book.tag (v.reg (high 0)) rs ∧
      Registered bank a idx cs ⟨(planter.loaded s i r).extra,h⟩ c f B keep := by
  obtain ⟨own,rest,heap,split_,arc,small,_,i,r,ptr,rd,arg,_⟩ := old.data
  have read : h.lookup i=some r := by rw [heap];exact retain _ _ _ _ (arc.reads _ _ rd)
  obtain ⟨_,_,_,_,_,gone,born,_⟩ := planter.loaded_ports s i r
  obtain ⟨head,stack,_⟩ := routed (planter.loaded s i r)
  refine ⟨i,r,own,rest,ptr,?_,?_,heap,split_,small,arc,?_,?_,(old.registry.shift (G:=planter) pointer ptr read).1⟩
  · rw [eq];exact Buckets.First.retain h frame _ _ read
  · simp [arg.1,Driver.kind]
  · unfold source
    rw [stack,gone]
    exact arg.2.1
  · unfold source
    rw [head,born,←old.registry.naming.1]
    exact arg.2.2

set_option maxRecDepth 4096 in
theorem adopt {keep : BlockImage j → Prop} {prog : Buckets.Renew.Prog} {N limit : ℕ}
    (shift : Registered bank a idx cs ⟨(planter.loaded s i r).extra,h⟩ c f B keep)
    (cut : B.fallback=some fb) (arc : Archive c own f idx q fb)
    (localHeap : h=own ∪ rest) (sep : own.Disjoint rest)
    (small : (frozen c f own).keys ⊆ B.rows.keys)
    (eq : s.heap=own ∪ (rest ∪ frame)) (dis : rest.Disjoint frame)
    (go : prog.Runs (source s i r) dst (fee+10+n) cap)
    (done : Feed.Published M c post idx (frozen c f own) (rest ∪ frame) fb ids a.book.tag rs f g e
      (source s i r) dst z tab n fee)
    (arity : z.2.arity≤limit) (price : fee≤Feed.work N M c idx rs+41450) :
    let out := one a idx (.publish ids rs)
    let d := atExtra post e
    ∃t k B',(invoke 105 prog).Runs (planter.loaded s i r) t (fee+10+n+5) cap ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Registered bank a out.ret.data cs ⟨t.extra,k⟩ d g B' keep ∧ Prepared a out.ret.data cs t k d g B' ∧
      Editable d k g out.ret.data (t.extra (operand 105 2)) B' limit ∧
      Publication c d f g h k ∧
      fee+10+n+5+29+d.potential g out.ret.data ≤
        c.potential f idx+allowance M post idx ids a.book.tag rs+plantRate N M*out.time := by
  obtain ⟨t,run,store,regs⟩ := invoke_runs (planter.loaded s i r) go
  subst dst
  obtain ⟨k,B',heap,sep,marked,ready,edit,move⟩ := collect shift cut arc
    localHeap sep small ((source_eq ..).trans eq) dis regs done arity
  have names := shift.naming
  have final := JournalAdapter.project a (done.resume.point.trans names.2.1)
    (done.resume.tag.trans names.1) (done.resume.exponent.trans names.2.2) idx ids rs
  refine ⟨t,k,B',run,heap,sep,marked,ready,edit,move,?_⟩
  have paid := done.paid
  rw [final] at paid
  have direct := Nat.mul_le_mul_left (Feed.rate N M)
    (JournalAdapter.clock_le a names.2.1 names.1 names.2.2 idx ids rs)
  have flat := Nat.mul_le_mul_left 41560 (one_pos a idx (.publish ids rs))
  dsimp only [plantRate]
  rw [Nat.add_mul]
  unfold Feed.work at price
  omega


end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
