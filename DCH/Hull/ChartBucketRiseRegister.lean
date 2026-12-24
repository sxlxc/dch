module

public import DCH.Hull.ChartBucketRiseTip
import Mathlib.Tactic

/-! During a height increase the caller holds both root operands and
there is no single routing entry. Detach the routing entry while keeping
the entire native incidence and resident invariants for the two enrolments. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}


def detach (epoch : Epoch) := {epoch with tree := {epoch.tree with root := .empty}}
def pause (c : Config) := {c with root := .nil}
def Detached (c : Config) (h : Rows 6) (m : Fleet) (epoch : Epoch) :=
  At (pause c) h m (detach epoch)

theorem detached (old : At c h m epoch)
    (joint : Joint c.registry c.extra c.pages c.page c.point k epoch.db.links m) :
    Detached c k m epoch :=
  ⟨⟨⟨∅,rfl,fun _ _ rd => by simp at rd,by simp⟩,by simp [detach,Sentinels.Symbolic.Root.nodes]⟩,
    joint,old.aligned,old.valid,old.distinct,old.bound⟩

namespace Detached
variable (old : Detached c h m epoch)
include old

theorem joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m :=
  (show At (pause c) h m (detach epoch) from old).joint

theorem grow (keep : Preserves h k) : Detached c k m epoch := by
  have on_ (j) (mem : j∈c.area m) : k.lookup j=h.lookup j := by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (old.joint.live mem)
    exact (keep _ _ rd).trans rd.symm
  have next := old.joint.mono on_
  obtain ⟨_,_,aligned,valid,distinct,limit⟩ := old
  exact ⟨⟨⟨∅,rfl,fun _ _ rd => by simp at rd,by simp⟩,by simp [detach,Sentinels.Symbolic.Root.nodes]⟩,
    next,aligned,valid,distinct,limit⟩

theorem added (slot : Vacant c m h p hd) (unused : ¬c.active i)
    (rd : h.lookup p=some w') (change : Added c i p h k epoch.db book w') (root_ : Word) :
    Detached (expand c book i p root_) k (Enrol.extend m p hd) epoch := by
  change At (pause c) h m (detach epoch) at old
  have add : Added (pause c) i p h k (detach epoch).db book w' :=
    ⟨change.registry,change.closed,change.live,change.old,change.head,change.back,change.same,change.storage⟩
  have vac : Vacant (pause c) m h p hd := ⟨slot.page,slot.free,slot.blank⟩
  refine ⟨⟨⟨∅,rfl,fun _ _ rd => by simp at rd,by simp⟩,by simp [detach,Sentinels.Symbolic.Root.nodes]⟩,
    add.page old vac rd unused,add.aligned old vac unused,old.valid,old.distinct,?_⟩
  intro j hj
  rcases (change.head_iff j).mp hj with eq|prior
  · subst j
    rw [(Enrol.dormant old unused).2.1]
    exact Nat.zero_le _
  · exact old.bound _ prior

theorem retained (slot : Vacant c m h p hd) (change : Added c i p h k epoch.db book w') :
    Retained c h k := by
  intro j hj
  have hits : c.registry.nodes.address (.line j)∈c.area m :=
    Finset.mem_union_right _ (BucketMemory.Native.loc_mem c.registry hj none)
  exact change.same _ (old.joint.live hits) (fun eq => slot.free (eq ▸ hits))

end Detached

theorem images_added (slot : Vacant c m h p hd) (i : ℕ) (book : Book) (root_ : Word) :
    images (expand c book i p root_) (Enrol.extend m p hd)=images c m := by
  have same : images c (Enrol.extend m p hd)=images c m := by
    apply Finset.biUnion_congr rfl
    intro j hj
    rw [Enrol.extend,Function.update_of_ne (fun (eq : j=p) => slot.new (eq ▸ hj))]
  unfold images at same ⊢
  simp only [Enrol.expand,Finset.biUnion_insert,same]
  simp [Enrol.extend,Enrol.start]

theorem register_runs (old : Detached c s.heap m epoch) (slot : Vacant c m s.heap p hd)
    (unused : ¬c.active i) (ptr : s.reg 45=.ptr p) (rd : s.heap.lookup p=some w') :
    ∃t book,PairPage.enroll.Runs s t 53 (s.size+4) ∧
      Added c i p s.heap t.heap epoch.db book w' ∧ t.reg 0=.ptr p := by
  let w := s.put 0 (.ptr p)
  have copy : PairPage.select.exec s=some w := by
    simp [w,PairPage.select,Merger.Physical.BridgeCode.assign,Script.exec,Atom.exec,Assignment.eval,ptr]
  have free : p∉BucketMemory.Native.storage c.registry := fun hit => slot.free (Finset.mem_union_right _ hit)
  obtain ⟨t,book,go,add,root⟩ := Enrol.register_runs (c:=c) (db:=epoch.db)
    (w.base (R:=14) (K:=33)) old.joint.registry old.joint.closed unused free _ rd rfl
  have run := (Registry.Native.register true).bank_runs (w.extra (R:=14) (K:=33)) go
  rw [Store.extend_base] at run
  have both := Routine.seq_runs 0 (PairPage.select.sound 0 copy).1 run
  refine ⟨_,book,both.mono (by decide) (max_le (by omega) le_rfl),add,?_⟩
  change (t.extend (w.extra (R:=14) (K:=33))).reg (Fin.castAdd 33 0)=_
  simp only [Store.extend,Fin.addCases_left,root]

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
