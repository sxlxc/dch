module

public import DCH.Hull.ChartEpochTicketAdmit
public import DCH.Hull.ChartEpochTicketLeaf
import Mathlib.Tactic

/-! From the active representation through the real insertion prefix, including every primary promotion, to the executable secondary journal. -/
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
open BucketMemory.Native (Joint storage overhead area capacity)
variable {db : Buckets.DB}

theorem occupancy (valid : Joint c.registry c.extra c.pages c.page c.point h db.links f) :
    c.space h f=h.keys.card-(ResidentFleet.region c.pages f).card+capacity c.pages f := by
  have live := valid.live
  have size : (c.area f).card=(ResidentFleet.region c.pages f).card+(storage c.registry).card :=
    Finset.card_union_of_disjoint valid.apart.symm
  have le := Finset.card_le_card live
  change (c.area f).card≤h.keys.card at le
  change (h.keys \ c.area f).card+(storage c.registry).card+_ = _
  rw [Finset.card_sdiff_of_subset live,size,←Nat.sub_sub,Nat.sub_add_cancel]
  rw [size] at le
  omega

theorem Serving.register_space (old : Serving a s h c f A)
    (update : Admission c d f h k) (eq : s.heap=h ∪ frame)
    (out : t.heap=k ∪ frame) (sep : k.Disjoint frame)
    {b : State hs baseHeap j} (reg_ : Registered bank b idx cs ⟨t.extra,k⟩ d f A)
    {n : ℕ} (bound : t.size≤s.size+n) :
    d.space k f≤c.space h f+n := by
  have right : s.size≤h.keys.card+frame.keys.card := by
    unfold Store.size
    rw [eq,Finmap.keys_union];exact Finset.card_union_le ..
  have left : t.size=k.keys.card+frame.keys.card := by
    unfold Store.size
    have apart : Disjoint k.keys frame.keys := Finset.disjoint_left.mpr (fun {_} hit => sep _ hit)
    rw [out,Finmap.keys_union,Finset.card_union_of_disjoint apart]
  obtain ⟨_,_,archive,_⟩ := old.index.expand
  rw [occupancy (c:=d) (h:=k) (db:=idx.db) reg_.joint,
    occupancy (c:=c) (db:=a.data.idx.db) archive.index.joint,update.pages]
  omega

theorem same_potential (update : Admission c d f h k) (idx : Buckets.Epoch) :
    d.potential f idx=c.potential f idx := by
  have heads : d.heads=c.heads := by
    ext u
    rw [Config.mem_heads,Config.mem_heads]
    exact update.active u
  simp only [Config.potential,Config.assets,Config.price,update.pages,update.exponent,heads]

/-- The private block invariant holds for the representation used by the
next physical operation. The predicate can refer to all active join trees. -/
structure Marked (a : State hs baseHeap j) (s : Work 105) (h : Rows 6)
    (c : Config) (f : Fleet) (A : ArchiveRows) (roots : Shape j) : Prop where
  stored : bank.Housed a ⟨s.extra,h⟩ c f A (BlockImage.satisfies roots)
  root : s.extra (operand 105 1)=c.root
  index : LocalIndex c h f a.data.idx (s.extra (operand 105 2)) A

theorem Marked.serving {roots : Shape j} (mark : Marked a s h c f A roots) :
    Serving a s h c f A := ⟨mark.stored.active,mark.root,mark.index⟩

theorem Serving.marked (old : Serving a s h c f A) : Marked a s h c f A (anyShape j) := by
  obtain ⟨scope,prior⟩ := old.active
  exact ⟨⟨scope,prior.staged⟩,old.root,old.index⟩

set_option maxRecDepth 4096 in
theorem Marked.begin_add {src₀ dst₀ : Shape j} (mark : Marked a s h c f A src₀)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live) (arg : Argument s p)
    (carry : Carries a p big room fresh src₀ dst₀) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃r after d,(handoff wires.add bank.insert).Runs s r
      ((Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1591) (s.size+334*plan.primary+38) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Prepared b a.data.idx plan.journal.ret r after d f A ∧
      Buffered bank b a.data.idx plan.journal.ret ⟨r.extra,after⟩ d f A (BlockImage.satisfies dst₀) ∧
      LocalIndex d after f a.data.idx (r.extra (operand 105 2)) A ∧
      d.space after f≤c.space h f+334*plan.primary+38 ∧
      d.potential f a.data.idx=c.potential f a.data.idx := by
  have old := mark.serving
  obtain ⟨scope,prior⟩ := mark.stored
  obtain ⟨r,after,d,go,heap,sep,command,update,kept⟩ := prior.add_with eq dis p big room fresh arg carry
  have image := command.original.forget
  have tag : c.tag=a.book.tag := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,layout,_⟩ := prior
    exact layout.ranks.tag
  have keys := SameKeys.intern (d:=d) a p tag image.naming.1
  have index := old.index.admitLine old.read keys update image
  rw [←protected_operands kept 2] at index
  have root := (protected_operands kept 1).trans (old.root.trans update.root.symm)
  refine ⟨r,after,d,go,heap,sep,index.prepare image root,command,index,?_,same_potential update _⟩
  rw [Nat.add_assoc]
  apply old.register_space update eq heap sep image
  rw [←Nat.add_assoc s.size _ 38]
  exact go.output_size

set_option maxRecDepth 4096 in
theorem Serving.begin_add (old : Serving a s h c f A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live) (arg : Argument s p) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃r after d,(handoff wires.add bank.insert).Runs s r
      ((Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1591) (s.size+334*plan.primary+38) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Prepared b a.data.idx plan.journal.ret r after d f A ∧
      Buffered bank b a.data.idx plan.journal.ret ⟨r.extra,after⟩ d f A ∧
      LocalIndex d after f a.data.idx (r.extra (operand 105 2)) A ∧
      d.space after f≤c.space h f+334*plan.primary+38 ∧
      d.potential f a.data.idx=c.potential f a.data.idx :=
  by
  obtain ⟨r,after,d,go,heap,sep,prepared,cmds,more⟩ :=
    old.marked.begin_add eq dis p big room fresh arg (carries_any a p big room fresh)
  exact ⟨r,after,d,go,heap,sep,prepared,cmds.forget,more⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
