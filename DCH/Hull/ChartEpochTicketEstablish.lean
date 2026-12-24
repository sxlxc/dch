module

public import DCH.Hull.ChartEpochTicketAdopt
import Mathlib.Tactic

/-! From a nonempty first publication to a searchable chart, including dispatch, termination, and resumption of the primary bank. -/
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

def establish := Routine.seq (port 0) planter.program (resume wires).code

def plantSpace (c : Config) (idx : Buckets.Epoch) (h : Rows 6) (ids : List ℕ) (rs : List Sentinels.Symbolic.Report) :=
  Feed.allocation c (h.keys.card+86+Feed.growth c idx rs) ids rs

theorem plant_capacity (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (c : Config)
    (idx : Buckets.Epoch) (ids : List ℕ) (rs : List Sentinels.Symbolic.Report) :
    reserved c frame (s.size+86+Feed.growth c idx rs) ids rs=
      plantSpace c idx h ids rs+frame.keys.card := by
  have apart : Disjoint h.keys frame.keys := Finset.disjoint_left.mpr (fun {_} hit => dis _ hit)
  unfold reserved Store.size plantSpace
  rw [eq,Finmap.keys_union,Finset.card_union_of_disjoint apart]
  congr 2
  omega


theorem raise_frame (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (part : h=own ∪ rest) (c : Config) (idx : Buckets.Epoch)
    (ids : List ℕ) (rs : List Sentinels.Symbolic.Report) :
    reserved c (rest ∪ frame) (s.size+86+Feed.growth c idx rs) ids rs ≤
      plantSpace c idx h ids rs+frame.keys.card := by
  rw [←plant_capacity eq dis]
  have small : frame.keys.card≤(rest ∪ frame).keys.card := by
    rw [Finmap.keys_union];exact Finset.card_le_card Finset.subset_union_right
  have big : (rest ∪ frame).keys.card≤s.size := by
    unfold Store.size
    simp only [eq,part,Finmap.union_assoc,Finmap.keys_union]
    exact Finset.card_le_card Finset.subset_union_right
  unfold reserved Feed.allocation
  omega

set_option maxRecDepth 4096 in
theorem Isolated.bootstrap_with {keep : BlockImage j → Prop} (old : Isolated a idx [.publish ids (rep₀::rs)] s h c f B fb keep)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (big : 256≤j) (empty : idx.tree.root=.empty) (blank : c.pages=∅)
    (logical : Buckets.Stream.Legal c idx ids a.book.tag (rep₀::rs))
    (room : 2*(rep₀::rs).length≤2*degree j)
    (last : a.data.idx=(one a idx (.publish ids (rep₀::rs))).ret.data) :
    let items := rep₀::rs
    let capacity := plantSpace c idx h ids items
    ∃t k d post g n B',establish.Runs s t n (capacity+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving a t k d g B' ∧
      bank.Housed a ⟨t.extra,k⟩ d g B' keep ∧
      t.extra machine.cursor=.nil ∧ t.extra (operand 105 1)=d.root ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project k) d.root ∧
      Editable d k g a.data.idx (t.extra (operand 105 2)) B' (2*items.length) ∧ Publication c d f g h k ∧
      d.space k g≤7*capacity ∧ post.exponent=j ∧
      Buckets.Stream.Legal post idx ids a.book.tag items ∧
      n+d.potential g a.data.idx≤c.potential f idx+allowance navTime post idx ids a.book.tag items+
        plantRate keyTime navTime*(one a idx (.publish ids items)).time := by
  obtain ⟨v,init_,start,priv,flag⟩ := planter.flag_runs s
  have begin_ := start.trans eq
  obtain ⟨i,r,own,extra,ptr,rd,kind,part,sep,small,arc,gone,born,shift⟩ := (old.transfer priv).packet begin_
  have before : v.heap=own ∪ (extra ∪ frame) := by rw [begin_,part,Finmap.union_assoc]
  have pieces := (Finmap.disjoint_union_left ..).mp (part ▸ dis : (own ∪ extra).Disjoint frame)
  have dis' := (Finmap.disjoint_union_right ..).mpr ⟨sep,pieces.1⟩
  rw [←old.registry.naming.2.2] at big room
  obtain ⟨dst,post,g,e,n,z,tab,go,done,arity⟩ :=
    Feed.bootstrap_runs rfl rfl big (source v i r) ((source_eq ..).trans before) dis' arc
      empty blank gone born logical room
  have size : (source v i r).size=s.size := congrArg (fun h => h.keys.card) ((source_eq ..).trans start)
  rw [size] at go
  have raised := go.mono le_rfl (raise_frame eq dis part c idx ids (rep₀::rs))
  obtain ⟨u,k,B',call,heap,apart,marked,next,planted,move,paid⟩ :=
    adopt (N:=keyTime) shift old.cut arc part sep small before pieces.2 raised done arity le_rfl
  rw [←last] at marked next planted paid
  obtain ⟨w,rest,mem,regs,finish_⟩ := stop_checked next
  have both := (rest.prepend init_ flag ptr rd kind call).runs
  have bounded := call.output_size
  have lower : s.size≤plantSpace c idx h ids (rep₀::rs)+frame.keys.card := by
    rw [←size]
    exact raised.input_size
  have full := Routine.seq_runs (port 0) both (resume_runs wires w)
  have endSize : w.size=u.size := congrArg (fun h => h.keys.card) mem
  rw [←regs] at marked
  obtain ⟨again,stop⟩ := marked.resume_with
  have same (i : Fin 7) := resumed.keep wires w (operand 105 i)
    (JournalAdapter.separated i (Fin.natAdd 39 (65 : Fin 66)))
  have edit_ : Editable (atExtra post e) k g a.data.idx ((resumed wires w).extra (operand 105 2))
      B' (2*(rep₀::rs).length) := by rw [same,regs];exact planted
  refine ⟨_,_,_,post,g,_,B',full.mono le_rfl (by omega),mem.trans heap,apart,
    ⟨again.active,(same 1).trans finish_.root,edit_.index⟩,again,stop,
    (same 1).trans finish_.root,finish_.layer,edit_,move,?_,done.resume.exponent.trans old.registry.naming.2.2,
    done.resume.logical _ _ _ _ logical,?_⟩
  · obtain ⟨_,_,⟨_,_,edit,_⟩⟩ := planted.global_
    exact (space_le edit.archive.index).trans
      (Nat.mul_le_mul_left _ (first_room heap apart (by omega)))
  · omega

set_option maxRecDepth 4096 in
theorem Isolated.bootstrap (old : Isolated a idx [.publish ids (rep₀::rs)] s h c f B fb)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (big : 256≤j) (empty : idx.tree.root=.empty) (blank : c.pages=∅)
    (logical : Buckets.Stream.Legal c idx ids a.book.tag (rep₀::rs))
    (room : 2*(rep₀::rs).length≤2*degree j)
    (last : a.data.idx=(one a idx (.publish ids (rep₀::rs))).ret.data) :
    let items := rep₀::rs
    let capacity := plantSpace c idx h ids items
    ∃t k d post g n B',establish.Runs s t n (capacity+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving a t k d g B' ∧
      t.extra machine.cursor=.nil ∧ t.extra (operand 105 1)=d.root ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project k) d.root ∧
      Editable d k g a.data.idx (t.extra (operand 105 2)) B' (2*items.length) ∧ Publication c d f g h k ∧
      d.space k g≤7*capacity ∧ post.exponent=j ∧
      Buckets.Stream.Legal post idx ids a.book.tag items ∧
      n+d.potential g a.data.idx≤c.potential f idx+allowance navTime post idx ids a.book.tag items+
        plantRate keyTime navTime*(one a idx (.publish ids items)).time :=
  by
  obtain ⟨t,k,d,post,g,n,B',run,heap,dis,service,_,tail⟩ :=
    old.bootstrap_with eq dis big empty blank logical room last
  exact ⟨t,k,d,post,g,n,B',run,heap,dis,service,tail⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
