module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericForest
import Mathlib.Tactic

/-! The packed directory and both extreme pointers depend only on fresh ordinary cells and the exact child descriptors. -/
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

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)
open PageEditMachine (keyRow descRow)
open QueryPageMachine (endpoint)
open BTree.Addressed.DirectoryMachine (Stored)
variable {h₀ h₁ h₂ : Rows 4} {lo hi root_ : ℕ}

namespace Numeric
open NavigationCommit (core ParentTip)
open NavigationRetirement (Owned)
open PagePackMachine (Forest)
open Arena (clearedRows)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flag : α→ℕ}
  {s₀ s₁ s₂ : NavigationPageArena.Mem}
  {fallback : Item α} {xs : List (Item α)} {arity : ℕ}
  {prev old : List ℕ} {cell hd_ : ℕ} {head : Word}
  {image : Incremental.ResidentBase.Image}

local notation "Packed" => Sentinels.Symbolic.RecordKeys.Store.pack

theorem collapse_eq (l r : Page α) (ps : List (Page α)) (present : ps≠[]) :
    (Page.collapse l ps).ret=(Page.collapse r ps).ret := by
  induction ps using Page.collapse.induct l with
  | case1 => contradiction
  | case2 => simp [Page.collapse]
  | case3 a b xs pass ih =>
    have yes : pass.ret≠[] := by simp [pass,Page.pairs]
    simpa only [Page.collapse,pass] using ih yes

theorem pack_eq (l r : Item α) (xs : List (Item α)) (present : xs≠[]) (arity : ℕ) :
    (Packed l xs arity).ret.dir=(Packed r xs arity).ret.dir :=
  collapse_eq (.tip l) (.tip r) (xs.map Page.tip) (by simpa using present)

theorem materialized {ys : List (Item ℕ)} {tip : Item ℕ}
    (present : ys≠[]) (sub : Kept base h₀)
    (trace : ∀(f : Item ℕ) (i : ℕ),
      Replayed id base h₂ a.ordinary f ys arity i (NavigationChildren.start a.children) cell)
    (kept : ∀j∈a.ordinary,∀r,h₂.lookup j=some r → h₀.lookup j=some r)
    (chain : Sequence h₀ a.children)
    (pins : Pointers h₀ a.children ys)
    (stream : Forest id base (NavigationChildren.start a.children) (ys.map Page.tip))
    (rd : h₀.lookup cell=some (descRow lo hi root_))
    (actual : Repointed h₀ p a.descriptor lo hi root_) :
    Independent h₀ p a (Packed tip ys arity).ret := by
  let st := (Packed tip ys arity).ret
  have nominal : PageCollectMachine.items st.dir=ys := by
    unfold st
    rw [NavigationCanonical.pack_items,ite_eq_right present]
  have local_ (k) (mv : Transfer h₀ k p a st) :
      Stored (fun v => id v.data) k (directory st.dir) root_ ∧
      k.lookup lo=some (keyRow (endpoint st.dir.low)) ∧ k.lookup hi=some (keyRow (endpoint st.dir.high)) := by
    let z := shared base k
    have linked : Forest id z (NavigationChildren.start a.children) (ys.map Page.tip) :=
      forest_shared mv sub chain (fun _ => id) (fun _ hit => nominal.symm ▸ hit) pins stream
    have entry : ∃f : Item ℕ,∃i,Ref id z (.tip f) i := by
      generalize NavigationChildren.start a.children=w at linked
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [List.map_cons] at linked
        cases linked with
        | cons _ ref _ => exact ⟨_,_,ref⟩
    obtain ⟨f,i,ref⟩ := entry
    have both : Kept z (shared h₀ k) :=
      fun j _ hit => common (sub j _ (shared_first _ _ j _ hit)) (shared_second _ _ j _ hit)
    have replayed := trace f i (shared_first _ _) both ref linked (fun j hj r hit => by
      have old := kept j hj r hit
      exact common old (mv.inside j (by simp [localRows,hj]) r old))
    rw [pack_eq f tip ys present] at replayed
    obtain ⟨l,u,m,desc,lower,upper,numeric⟩ := replayed.read
    have eq := Option.some.inj ((shared_first _ _ _ _ desc).symm.trans rd)
    have le := Word.ptr.inj (congrFun eq 0)
    have ri := Word.ptr.inj (congrFun eq 1)
    have rt := Word.ptr.inj (congrFun eq 2)
    subst l u m
    exact ⟨numeric.mono (shared_second _ _),shared_second _ _ _ _ lower,shared_second _ _ _ _ upper⟩
  obtain ⟨m,desc⟩ := actual.desc
  exact ⟨⟨root_,actual.entry,fun mv => (local_ _ mv).1⟩,lo,hi,m,desc,fun mv => (local_ _ mv).2⟩

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
