module

public import DCH.Hull.ChartSlotArchivePut
import Mathlib.Tactic

/-! Across the entire tagged insertion the release spine still connects each surviving base directly to its card. Determinism applies the result to any cost certificate for the same PM routine. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {td te : TicketTree.Directory} {xs ys : List ℕ} {P : ℕ}
  {u : Bench} {q : Point} {charge : ℕ}
  {past : Grove.Archived rep j} {L : Finset Point} {K : Rows 9} {next : ℕ → ℕ}
  {d' : JoinDelete.Physical.Directory}


def CardLinks (H : Rows 9) (w h : Rows 6) :=
  ∀i∈H.keys,∀row,w.lookup i=some row → ∃u,h.lookup i=some u ∧ u 5=row 5

set_option maxRecDepth 4096 in
theorem insert_links (v : Tagged hs hp j) (p : Point) (big : 256≤j) (room : v.data.count+1≤2^(j+1)) (fresh_ : p∉v.data.live)
    (s : Panel) (ok : Occupied v d db ids (panel s) m w frame H mate)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p))
    {z : Panel} {ticks peak : ℕ} (issued : taggedInsert.Runs s z ticks peak) :
    CardLinks H w z.heap := by
  let input := panel s
  obtain ⟨u,y_,J,uMate,r,base,occ,run,mid_,keep,ext,unused,data_,root,ptr,_,same⟩ :=
    packed_leaf input p x y ok.start
  let dir := withLeaf d p r base occ
  let a : Panel := (u.extend (Store.extra (R:=26) (K:=6) s.base)).extend (Store.extra (R:=32) (K:=3) s)
  have bp : dir.base p=base := Function.update_self ..
  have leaf_located : Located dir J p := by
    unfold Located;rw [bp];exact ⟨_,data_.point,rfl,rfl⟩
  have base_ptr : a.reg 3=.ptr (dir.base p) := by rw [bp];exact ptr
  obtain ⟨l,h,tag,attached,ports,new_,spares,prior⟩ :=
    put_card_runs a (by simp only [panel,a,Store.base_extend];exact mid_) base_ptr leaf_located arg handle active
  have eqA : panel a=u := by simp only [panel,a,Store.base_extend]
  rw [eqA] at ports
  have same_ (i) (hit : RankPorts i) : (panel l).reg (reg i)=input.reg (reg i) :=
    (congrFun ports i).trans (same i hit)
  have leafptr : (panel l).reg 22=.ptr r := (congrFun ports 22).trans root
  obtain ⟨state,leaf,roots⟩ := leaf_state v p fresh_ input (panel l) J r base occ
    ok.state ok.roots ext data_ leafptr same_
  have created : Occupied v dir db ids (panel l) m h frame J uMate :=
    ⟨attached,state,ok.rank.more ext,roots,ok.empty⟩
  let engine : Engine := l.base
  obtain ⟨t,k,z,K,next,d',e,js,go,finish,keep',safe,picked,commands,more,held⟩ :=
    insert_ready_runs_routed v p big room fresh_ (panel l) engine.extra created leaf
  have tmp_ := (compile makeLeaf).bank_runs (Store.extra (R:=26) (K:=6) s.base) run
  unfold input panel at tmp_;rw [Store.extend_base] at tmp_
  have bank := ((compile makeLeaf).bank 6).bank_runs (Store.extra (R:=32) (K:=3) s) tmp_
  rw [Store.extend_base] at bank
  change insertReady.Runs (engine.base.extend engine.extra) _ _ _ at go
  rw [Store.extend_base] at go
  have carry := insertReady.bank_runs (Store.extra (R:=32) (K:=3) l) go
  unfold engine at carry;rw [Store.extend_base] at carry
  have both := Routine.seq_runs 0 bank (Routine.seq_runs 0 tag carry)
  have eq := JoinDelete.Physical.SlotSplice.Scratch.same issued both
  rw [eq]
  intro i hi row rd
  obtain ⟨v,old,saved⟩ := keep.link _ _ rd
  have start : Start (panel a) y_ frame J uMate := by rw [eqA];exact mid_
  have off : i≠dir.base p := by rw [bp];exact fun e => unused (e ▸ hi)
  have fixed := put_link a start base_ptr leaf_located arg handle tag old off
  have sep : i∉frame := mid_.data.disjoint _ (Finmap.mem_of_lookup_eq_some old)
  have heap : l.heap=h ∪ frame := attached.data.union
  rw [heap,Finmap.union_comm_of_disjoint attached.data.disjoint,Finmap.lookup_union_right sep] at fixed
  obtain ⟨u,post,link⟩ := keep'.link _ _ fixed
  refine ⟨u,?_,link.trans saved⟩
  change t.heap.lookup i=some u
  have heap_ : t.heap=z ∪ frame := finish.start.data.union
  rw [heap_,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some post),post]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
