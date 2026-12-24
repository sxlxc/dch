module

public import DCH.Hull.ChartEpochTicketResidents
import Mathlib.Tactic

/-! Execute an entire resident publication journal, including the terminating test, and restore the public query representation. -/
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

private theorem join_cost {p q r v x y fee added w l : ℕ}
    (test : 1≤x)
    (paid : l+q≤p+added+v*x)
    (cost : w+r≤q+fee+(v+21)*y+6) :
    l+21+w+r≤p+(added+fee)+(v+21)*(x+y)+6 := by
  rw [Nat.mul_add,Nat.add_mul]
  omega

private theorem join_size {u v w m n : ℕ}
    (a : v≤u+7*m) (b : w≤v+7*n) : w≤u+7*(m+n) := by omega

private theorem join_peak {p q f j x y n m a b s : ℕ}
    (first : a≤p+residentRoom j m x)
    (limit : b≤q+residentRoom j n y+f)
    (initial : s≤p+f)
    (space : q≤p+7*m) :
    max s (max (a+f) b)≤p+residentRoom j (m+n) (x+y)+f := by
  unfold residentRoom at *
  omega

set_option maxRecDepth 4096 in
/-- Keep the coefficient symbolic during induction so the kernel need not evaluate
the concrete instruction count of the nested comparison programs. -/
theorem Isolated.execute {keep : BlockImage j → Prop} {unitCost : ℕ} (factor : JournalAdapter.multiplier keyTime navTime=unitCost)
    (old : Isolated a idx cs s h c f B fb keep)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame)
    (root : s.extra (operand 105 1)=c.root)
    (big : 256≤j) (ready : Resident a c idx cs fee n) :
    let out := batch a idx cs
    ∃t k d g w cap,machine.Checked s t w cap ∧
      cap≤c.space h f+residentRoom j n out.time+frame.keys.card ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      t.extra (operand 105 1)=d.root ∧ Isolated a out.ret.data [] t k d g B fb keep ∧
      d.space k g≤c.space h f+7*n ∧
      w+d.potential g out.ret.data≤c.potential f idx+fee+(unitCost+21)*out.time+6 := by
  induction cs generalizing idx c f h s fee n with
  | nil =>
    cases ready
    obtain ⟨t,run,heap,same,new⟩ := old.stop
    have bound := (old.localIndex.prepare old.registry.forget root).room eq
    exact ⟨t,h,c,f,6,s.size,run,by omega,heap.trans eq,apart,by rw [same];exact root,new,
      by omega,show 6+c.potential f idx≤c.potential f idx+0+(unitCost+21)*0+6 by omega⟩
  | cons cmd cs ih =>
    cases ready with
    | @cons ids rs _ _ fee n history found tail =>
      have legal := publication_legal old.registry.forget history
      obtain ⟨v,init_,start,priv,flag⟩ := machine.flag_runs s
      have nextRoot : v.extra (operand 105 1)=c.root := by rw [priv,root]
      obtain ⟨i,row,u,g,e,l,k,ptr,rd,kind,call,heap,dis,node,rdy,_,_,space,paid⟩ :=
        (old.transfer priv).renew (start.trans eq) apart flag nextRoot big legal found
      obtain ⟨t,after,d,b,w,cap,run,limit,out,away,last,active,size,cost⟩ :=
        ih rdy heap dis node (tail.relabel e)
      have before := resident_peak old.registry.forget ids rs
      have initial := (old.localIndex.prepare old.registry.forget root).room eq
      have test := one_pos a idx (.publish ids rs)
      refine ⟨t,after,d,b,_,_,run.prepend init_ flag ptr rd kind call,?_,out,away,last,active,?_,?_⟩
      · exact join_peak before limit initial space
      · exact join_size space size
      · rw [factor] at paid
        have final := join_cost test paid cost
        exact final

set_option maxRecDepth 4096 in
theorem Isolated.complete_with {keep : BlockImage j → Prop} {unitCost : ℕ} (factor : JournalAdapter.multiplier keyTime navTime=unitCost)
    (old : Isolated a idx cs s h c f B fb keep)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame)
    (root : s.extra (operand 105 1)=c.root)
    (big : 256≤j) (ready : Resident a c idx cs fee n)
    (last : a.data.idx=(batch a idx cs).ret.data) :
    let out := batch a idx cs
    ∃t k d g w,finish.Runs s t w (c.space h f+residentRoom j n out.time+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving a t k d g B ∧
      bank.Housed a ⟨t.extra,k⟩ d g B keep ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j a.data.idx a.book.tag (Arena.project k) d.root ∧
      d.space k g≤c.space h f+7*n ∧
      w+d.potential g a.data.idx≤c.potential f idx+fee+(unitCost+21)*out.time+8 := by
  obtain ⟨u,k,d,g,w,cap,loop,bound,heap,dis,node,rdy,size,cost⟩ :=
    old.execute factor eq apart root big ready
  rw [←last] at rdy cost
  have full := Routine.seq_runs (port 0) loop.runs (resume_runs wires u)
  obtain ⟨again,stop⟩ := rdy.registry.resume_with
  have same (i : Fin 7) := resumed.keep wires u (operand 105 i)
    (JournalAdapter.separated i (Fin.natAdd 39 (65 : Fin 66)))
  refine ⟨_,k,d,g,_,full.mono le_rfl (max_le bound (loop.runs.output_size.trans bound)),heap,dis,
    ⟨again.active,(same 1).trans node,?_⟩,again,stop,(rdy.localIndex.prepare rdy.registry.forget node).layer,size,?_⟩
  · rw [same];exact rdy.localIndex
  · exact (show ∀ {v y x : ℕ}, v+y≤x+6 → v+(1+1)+y≤x+8 from by intros;omega) cost

theorem Isolated.complete {unitCost : ℕ} (factor : JournalAdapter.multiplier keyTime navTime=unitCost)
    (old : Isolated a idx cs s h c f B fb)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame)
    (root : s.extra (operand 105 1)=c.root)
    (big : 256≤j) (ready : Resident a c idx cs fee n)
    (last : a.data.idx=(batch a idx cs).ret.data) :
    let out := batch a idx cs
    ∃t k d g w,finish.Runs s t w (c.space h f+residentRoom j n out.time+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving a t k d g B ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j a.data.idx a.book.tag (Arena.project k) d.root ∧
      d.space k g≤c.space h f+7*n ∧
      w+d.potential g a.data.idx≤c.potential f idx+fee+(unitCost+21)*out.time+8 := by
  obtain ⟨t,k,d,g,w,run,heap,dis,service,_,post⟩ :=
    old.complete_with factor eq apart root big ready last
  exact ⟨t,k,d,g,w,run,heap,dis,service,post⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
