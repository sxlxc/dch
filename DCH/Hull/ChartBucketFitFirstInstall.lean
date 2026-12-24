module

public import DCH.Hull.ChartBucketFitFirstSeal
import Mathlib.Tactic

/-! Check the initial navigation construction on the heap excluding
the caller rows. Determinism identifies its pointers with those from
the ordinary installation proof. -/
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

namespace Shield
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open NavigationBuildMachine (Bounds)
open NavigationCommit (core)
variable {α : Type} {addr slot_ : α→ℕ} {tag : Point→ℕ}
    {xx yy : Sentinels.Symbolic.RecordKeys.Item α}


theorem install (s : PairPage.Mem) (head : s.reg 17=w)
    (count : s.reg 40=.scalar ((2:ℕ):ℝ))
    (tip : Ref addr (Arena.project (mask s.heap A)) (.tip xx) i)
    (stream : Forest addr (Arena.project (mask s.heap A)) w [.tip xx,.tip yy])
    (left : Bounds addr slot_ fb tag (Arena.project (mask s.heap A)) xx)
    (right : Bounds addr slot_ fb tag (Arena.project (mask s.heap A)) yy)
    (live : A⊆s.heap.keys) :
    ∃u time peak r d a,NavigationInstall.program.Runs s u time peak ∧ u.reg 45=.ptr r ∧
      Held (Arena.project u.heap) r 3 (.ptr d) ∧ Held (Arena.project u.heap) r 1 (.ptr a) ∧
      Visible addr slot_ fb tag u.heap r a (PairPage.pair xx yy) A ∧
      ∀i,marker u.heap d=some (.ptr i) → i∉A := by
  obtain ⟨t,r,d,a,term,mk,_,seed,res,desc,_,arity_,hd,_,_,keys,old,fresh,_⟩ :=
    NavigationResidentCreate.create_runs s w head
  have inherited (B : Finset ℕ) (le : B⊆A) :
      Kept (Arena.project (mask s.heap A)) (core (Arena.clearedRows t.heap []) r d a B.toList) := by
    rw [NavigationPageArena.flat]
    intro j row rd
    have mem : j∈(mask s.heap A).keys := (Arena.project_keys _) ▸ Finmap.mem_of_lookup_eq_some rd
    rw [mask_keys] at mem
    obtain ⟨hit,off⟩ := Finset.mem_sdiff.mp mem
    have nr : j≠r := fun eq => fresh r (by simp) (eq ▸ hit)
    have nd : j≠d := fun eq => fresh d (by simp) (eq ▸ hit)
    have na : j≠a := fun eq => fresh a (by simp) (eq ▸ hit)
    have nb : j∉B := fun inside => off (le inside)
    simp only [Arena.clearedRows_lookup,List.mem_cons,Finset.mem_toList,nr,nd,na,nb,or_false,
      ↓reduceIte,Arena.project_lookup,List.not_mem_nil,old _ hit]
    simpa only [Arena.project_lookup,lookup_mask _ off] using rd
  have safe : A⊆(Arena.clearedRows t.heap []).keys := by
    intro j hj
    rw [NavigationProtectedRefresh.cleared_keys,keys]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (live hj)))),by simp⟩
  have one : Kept (Arena.project (mask s.heap A)) (core (Arena.clearedRows t.heap []) r d a []) := by
    simpa using inherited ∅ (Finset.empty_subset _)
  have two : Kept (Arena.project (mask s.heap A)) (core (Arena.clearedRows t.heap []) r d a (More A [])) :=
    inherited A (Finset.Subset.refl _)
  have bound (e) (mem : e∈(if [xx,yy]=[] then [xx] else [xx,yy])) :
      Bounds addr slot_ fb tag (Arena.project (mask s.heap A)) e := by
    simp at mem
    rcases mem with rfl|rfl <;> assumption
  obtain ⟨u,ord,_,_,_,_,_,build,_,_,_,ptr,post,_⟩ :=
    NavigationRepack.repack_runs addr slot_ id (fun _ : ℕ => 0) t r xx [xx,yy] 2 [] [] seed hd
      (by simp) res (arity_.trans count) (tip.mono one) (stream.mono one)
      (fun e mem => (bound e mem).mono one)
  obtain ⟨v,_,_,replay,vis,marker_⟩ := repack addr slot_ t xx [xx,yy] 2 [] [] seed hd
    (by simp) res (arity_.trans count) (tip.mono two) (stream.mono two)
    (fun e mem => (bound e mem).mono two) safe
  obtain rfl := PairPage.identical build replay
  obtain ⟨row,rd,link⟩ := post.tip.field
  obtain ⟨header,read,hdr,_⟩ := post.base.ports
  rw [PairPage.packed] at vis
  exact ⟨u,_,_,r,d,a,Routine.seq_runs 0 mk build,ptr,
    ⟨_,LeafPage.data (localKept _ _ _ _ rd),link⟩,⟨_,LeafPage.data (localKept _ _ _ _ read),hdr⟩,
    vis,fun i hit mem => terminal mk head desc i (marker_.symm.trans hit) (live mem)⟩

end Shield

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
