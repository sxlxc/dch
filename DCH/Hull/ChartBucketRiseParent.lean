module

public import DCH.Hull.ChartBucketRiseAdmit
import Mathlib.Tactic

/-! Install a parent of two arbitrary height-one pages. The proof
retains both entry operands across the directory allocator and registrar. -/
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

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}


def parent : Local := .seq 62 (PairPage.program.bank 16) admitPage

structure Fork (c post : Config) (m b : Fleet) (h mid k : Rows 6) (epoch : Epoch) (i p d hd : ℕ)
    (id_ pick : Branch→ℕ) (node other : Branch) (fb : Row) (tag : Point→ℕ)
    (cs : List Cell) (ord nav : List ℕ) (A : Finset ℕ) : Prop where
  built : PairPage.Built id_ pick fb tag (entry node) (entry other) h mid p d hd cs ord nav
  visible : Shield.Visible id_ pick fb tag mid p hd (PairPage.pair (entry node) (entry other)) A
  marker_ : ∀i,marker mid d=some (.ptr i) → i∉A
  size : mid.keys.card≤h.keys.card+60
  before : Detached c h m epoch
  new_ : NewPage c post m b mid k epoch i p hd

theorem parent_runs (old : Detached c src.heap m epoch) (unused : ¬c.active i)
    (left : NavigationBuildMachine.Bounds id_ pick fb c.tag (Arena.project (mask src.heap A)) (entry node))
    (right : NavigationBuildMachine.Bounds id_ pick fb c.tag (Arena.project (mask src.heap A)) (entry other))
    (live : A⊆src.heap.keys)
    (lo : src.reg 0=.ptr (id_ node)) (hi : src.reg 1=.ptr (id_ other)) :
    ∃dst post b mid p d hd cs ord nav,parent.Runs src dst 41114 (src.size+64) ∧
      Fork c post m b src.heap mid dst.heap epoch i p d hd id_ pick node other fb c.tag cs ord nav A ∧
      dst.reg 0=.ptr p ∧ dst.reg 47=src.reg 47 ∧ dst.reg 48=src.reg 48 := by
  let low := src.base (R:=47) (K:=16)
  have widen := NavigationSpliceRepack.projected (mask_keep src.heap A)
  obtain ⟨t,p,d,hd,cs,ord,nav,go,ptr,made⟩ := PairPage.program_runs low (left.mono widen) (right.mono widen) lo hi
  have shield := Shield.pair go ptr made left right lo hi live
  have call := PairPage.program.bank_runs (src.extra (R:=47) (K:=16)) go
  unfold low at call
  rw [Store.extend_base] at call
  let tmp := t.extend (src.extra (R:=47) (K:=16))
  have up : tmp.reg 45=.ptr p := (Flat.low t (src.extra (R:=47) (K:=16)) 45).trans ptr
  have slot := made.vacant (show At (pause c) src.heap m (detach epoch) from old)
  have fresh : Vacant c m t.heap p hd := ⟨slot.page,slot.free,slot.blank⟩
  obtain ⟨dst,post,b,step,receipt,back,keep,keep'⟩ :=
    admitPage_runs (src:=tmp) (old.grow made.keep) fresh unused up
  have all_ := Routine.seq_runs 62 call step
  have cost : tmp.size≤src.size+60 := go.output_size
  refine ⟨dst,post,b,t.heap,p,d,hd,cs,ord,nav,all_.mono (by decide) ?_,
    ⟨made,shield.1,shield.2,cost,old,receipt⟩,back,keep,keep'⟩
  change max (src.size+60) (tmp.size+4)≤src.size+64
  omega

namespace Fork

variable {tag : Point→ℕ} (built : Fork c post m b h q k epoch i p d hd id_ pick node other fb tag cs ord nav A)
include built

theorem save : Preserves h k :=
  built.new_.saved built.built.keep (fun mem => (built.built.apart p mem).2.2.2.1 rfl)

theorem keep (pre : Preserves source (frozen c m h)) : Preserves source (frozen post b k) := by
  have sub : source.keys⊆h.keys := (Payload.kept pre).trans (Payload.kept (mask_keep h _))
  apply built.new_.keep _ (fun hit => (built.built.apart _ (sub hit)).2.2.2.1 rfl)
    (fun hit => (built.built.apart _ (sub hit)).2.2.2.2.2 rfl)
  intro j row rd
  have seen := pre _ _ rd
  have active : j∈(mask h (c.area m)).keys := Finmap.mem_of_lookup_eq_some seen
  rw [mask_keys] at active
  rw [frozen,lookup_mask _ (Finset.mem_sdiff.mp active).2]
  exact built.built.keep _ _ (mask_keep _ _ _ _ seen)

theorem proof : Shield.Visible id_ pick fb tag k p hd (PairPage.pair (entry node) (entry other)) A :=
  built.visible.move built.new_.project

theorem space : post.space k b≤c.space h m+66 := by
  have fees := built.new_.space
  have price : c.space q m≤c.space h m+60 := PairPage.space (c:=pause c)
    (show At (pause c) h m (detach epoch) from built.before) built.built.keep built.size
  omega

end Fork
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
