module

public import DCH.Hull.ChartBucketRisePatchFitResult
import Mathlib.Tactic

/-! The logical entry sequence exposed by the address-level directory edits. -/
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

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open Sentinels.Symbolic (nodes powers)
variable {α : Type} {g₀ g₁ : ℕ → Sentinels.Symbolic.Site} {tX : Tier n} {yT : Tier (height+1)}
    {ok_ pred_ : Tier n → Prop} {qX : Sentinels.Symbolic.Page (Tier n)}
namespace SymbolicPath

private theorem pairs_items (xs : List (Sentinels.Symbolic.Page α)) :
    (Sentinels.Symbolic.Page.pairs xs).ret.flatMap Sentinels.Symbolic.Page.items=xs.flatMap Sentinels.Symbolic.Page.items := by
  induction xs using Sentinels.Symbolic.Page.pairs.induct with
  | case1 | case2 => rfl
  | case3 a b xs ih => simp only [Sentinels.Symbolic.Page.pairs,List.flatMap_cons,
      Sentinels.Symbolic.Page.link,Sentinels.Symbolic.Page.items,ih,List.append_assoc]

private theorem collapse_items (fallback : Sentinels.Symbolic.Page α) (xs : List (Sentinels.Symbolic.Page α)) :
    (Sentinels.Symbolic.Page.collapse fallback xs).ret.items=if xs=[] then fallback.items else xs.flatMap Sentinels.Symbolic.Page.items := by
  induction xs using Sentinels.Symbolic.Page.collapse.induct fallback with
  | case1 => simp [Sentinels.Symbolic.Page.collapse]
  | case2 a => simp [Sentinels.Symbolic.Page.collapse]
  | case3 a b xs pass ih =>
    have nonempty : pass.ret≠[] := by simp [pass,Sentinels.Symbolic.Page.pairs]
    rw [ite_eq_right nonempty] at ih
    rw [show (Sentinels.Symbolic.Page.collapse fallback (a::b::xs)).ret=
      (Sentinels.Symbolic.Page.collapse fallback pass.ret).ret by rw [Sentinels.Symbolic.Page.collapse],ih]
    simpa using pairs_items (a::b::xs)

theorem pack_items (fallback : Sentinels.Symbolic.Item α) (xs : List (Sentinels.Symbolic.Item α)) (n : ℕ) :
    (Sentinels.Symbolic.Store.pack fallback xs n).ret.dir.items=if xs=[] then [fallback] else xs := by
  change (Sentinels.Symbolic.Page.collapse (.tip fallback) (xs.map Sentinels.Symbolic.Page.tip)).ret.items=_
  rw [collapse_items]
  simp [Sentinels.Symbolic.Page.items,List.flatMap_map]

theorem collect_items (p : Sentinels.Symbolic.Page α) (xs : List (Sentinels.Symbolic.Item α)) :
    (p.collect xs).ret=p.items++xs := by
  induction p generalizing xs with
  | tip => rfl
  | fork _ _ _ _ _ _ ih il => simp only [Sentinels.Symbolic.Page.collect,Sentinels.Symbolic.Page.items,ih,il,List.append_assoc]

theorem around (fs : List (Sentinels.Symbolic.Page.Frame α)) :
    ∃ls rs,∀p : Sentinels.Symbolic.Page α,
      (Sentinels.Symbolic.Page.close fs p).ret.items=ls++p.items++rs := by
  induction fs with
  | nil => exact ⟨[],[],fun _ => (List.append_nil _).symm⟩
  | cons f fs ih =>
    obtain ⟨ls,rs,wrap⟩ := ih
    cases f with
    | left r =>
      refine ⟨ls,r.items++rs,fun p => ?_⟩
      simp only [Sentinels.Symbolic.Page.close,wrap,Sentinels.Symbolic.Page.Frame.enclose,
        Sentinels.Symbolic.Page.link,Sentinels.Symbolic.Page.items,List.append_assoc]
    | right l =>
      refine ⟨ls++l.items,rs,fun p => ?_⟩
      simp only [Sentinels.Symbolic.Page.close,wrap,Sentinels.Symbolic.Page.Frame.enclose,
        Sentinels.Symbolic.Page.link,Sentinels.Symbolic.Page.items,List.append_assoc]

theorem contexts (c : Config) (x : Leaf) {t : Tier (n+1)} (well : Well n ok_ t.2.dir) :
    let f := Up.focus c x n t
    ∃ls rs,t.2.dir.items=ls++Sentinels.Symbolic.entry n f.entry.data::rs ∧
      ∀p,(Sentinels.Symbolic.Page.close f.path p).ret.items=ls++(p.items++rs) := by
  obtain ⟨ls,rs,wrap⟩ := around (Up.focus c x n t).path
  refine ⟨ls,rs,?_,fun p => (wrap p).trans (List.append_assoc ..)⟩
  have back := (retrace (powers c.tag) x well []).2
  have original : (Sentinels.Symbolic.Page.close (Up.focus c x n t).path
      (.tip (Sentinels.Symbolic.entry n (Up.focus c x n t).entry.data))).ret=t.2.dir := back
  exact (congrArg Sentinels.Symbolic.Page.items original.symm).trans ((wrap _).trans (List.append_assoc ..))

theorem well_map (valid : Well n ok_ qX)
    (lift : ∀y,ok_ y → Sentinels.Symbolic.entry n y∈qX.items → pred_ y) : Well n pred_ qX := by
  induction valid with
  | tip hy => exact .tip (lift _ hy List.mem_cons_self)
  | link _ _ l r =>
    exact .link (l (fun y hy mem => lift y hy (List.mem_append_left _ mem)))
      (r (fun y hy mem => lift y hy (List.mem_append_right _ mem)))

theorem cache_map (valid : Cached g₀ n tX) (eq : ∀i∈nodes n tX,g₁ i=g₀ i) : Cached g₁ n tX := by
  induction n with
  | zero => rw [Cached];exact (eq _ List.mem_cons_self).trans valid
  | succ n ih =>
    rw [Cached] at valid ⊢
    refine ⟨(eq _ List.mem_cons_self).trans valid.1,well_map valid.2 fun y hy mem => ih hy ?_⟩
    intro i hi
    have data : (Sentinels.Symbolic.entry n y).data=y := by cases n <;> rfl
    exact eq _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mem,data.symm ▸ hi⟩))

end SymbolicPath

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
