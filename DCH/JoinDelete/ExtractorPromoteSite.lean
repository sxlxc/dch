module

public import DCH.JoinDelete.ExtractorPromoteFrame
import Mathlib.Tactic

/-! A concrete extractor site with a leaf as its smaller child. The representation describes the old cache and its retained rows. The program and its space allowance are derived. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

namespace Promote
open Merger.Physical.BridgeCode (Script Atom)
open ExtractorMove (View)
variable {node owner cap root : ℕ} {xs pre post outer : List Cell} {x : Cell}
  {live : Point → Bool} {X : Finset Point} {a b : TraversalState Cache} {k : Storage}

variable {initial : Storage} {allRows : List Cell}

variable {m : Mem} {parent limit : ℕ} {pivot : Cell} {ps : List Point} {send : Bool}
  {X₀ : List Point}

def core (m : Mem) (a : TraversalState Cache) (X : List Point) (parent node owner dir l r : ℕ)
    (A B outer : List Cell) (es : List Item) : Storage :=
  let u := loaded m node owner a.store X.toFinset
  let h := (armed u parent node owner dir outer).heap
  Reclaim.erased h (Reclaim.privateRows dir l r (locate es) A B++addresses A B)

/-- Physical facts before promotion, without a smaller program or postconditions on its result. -/
structure Entry (D : Physical.Directory) (live : Point → Bool) (send : Bool)
    (m : Mem) (a : TraversalState Cache) (X : List Point)
    (parent node owner : ℕ) (pivot : Cell) (ps : List Point) where
  dir : ℕ
  l : ℕ
  r : ℕ
  A : List Cell
  B : List Cell
  outer : List Cell
  es : List Item
  first : FingerTree.Code.read m.heap parent 1=some (head outer)
  directory : FingerTree.Code.read m.heap parent 0=some (.ptr dir)
  cache : let u := loaded m node owner a.store X.toFinset
    let s := armed u parent node owner dir outer
    Ready ⟨(Store.base (K:=6) s).reg,s.heap⟩ (inputsAt false a.store X.toFinset) dir l r A B es
  points : outer.map Cell.point=UpperChain (a.store∪X.toFinset)
  held : Storage
  cells : List Cell
  tree : a.tree=.leaf (cells.map Cell.point)
  leaf : Leaf D (core m a X parent node owner dir l r A B outer es) node cells
  view : View (core m a X parent node owner dir l r A B outer es) outer X.toFinset owner
  frame : Frame D (core m a X parent node owner dir l r A B outer es) held parent node owner
    outer cells pivot send ps (m.reg 0)
  links : Stacks D live parent owner (core m a X parent node owner dir l r A B outer es) cells

local notation "entry_" => Entry D live send m a X₀ parent node owner pivot ps
local notation "moves_" => (vertexFinset a.store ∩ vertexFinset (a.store∪X₀.toFinset))
local notation "allow_" => (m.size + 9*Finset.card moves_+3)
local notation "step_" => (CheckedRun.atForm publicOps live Form.leaf)

def Entry.site (e : entry_) : RebuildSite (program.bank 6) step_ live D send m a X₀
    parent node owner pivot ps allow_ := by
  let initial := core m a X₀ parent node owner e.dir e.l e.r e.A e.B e.outer e.es
  refine ⟨Rep D initial node e.cells,m.size,e.outer,e.dir,e.l,e.r,e.A,e.B,e.es,
    e.frame.scan live m.size X₀.toFinset,e.first,e.directory,e.cache,
    ⟨⟨⟨e.cells,e.tree,e.leaf,List.Subset.refl _,rfl,fun _ _ _ _ _ _ => rfl⟩,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,
      e.view,Nat.le_add_right ..⟩,fun _ _ => e.frame.children,fun _ _ => e.frame.return_,
      fun _ _ low state => e.frame.pending_ state low,e.points,?_⟩
  intro h b state
  obtain ⟨ys,eq,_,sub,_⟩ := state.contents
  have no : newlyVisible a.store b.store=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq test
    apply of_decide_eq_true test
    have own := upperVertices_subset _ (mem_upperChain.mp hq)
    rw [TraversalState.store,eq,Node.store] at own
    rw [TraversalState.store,e.tree,Node.store,←e.leaf.points]
    exact List.map_subset _ sub (List.mem_toFinset.mp own)
  rw [no,List.length_nil]
  omega

theorem Entry.invoke (e : entry_) (cacheState : Cache) (table : LocatorTable)
    (source : m.reg 12=.ptr parent) (counts : Counts m.heap parent node owner a.store X₀.toFinset)
    (old : Disjoint a.store X₀.toFinset) (vis : X₀.toFinset⊆vertexFinset (a.store∪X₀.toFinset)) (need : needsExtraction a.store X₀.toFinset)
    (absent : pivot.point∉a.store∪X₀.toFinset) :
    let u : TraversalState Cache := ⟨.fork a.tree (.leaf X₀) cacheState table,a.mergerTime,a.mergerUnits⟩
    ∃ n z,(operation (program.bank 6)).Runs m n (ForkPath.clock z-ForkPath.clock u) allow_ ∧ ForkPath.clock u≤ForkPath.clock z ∧
      CheckRun publicOps (.branch true .leaf .leaf) step_ u z ∧ Rebuilt (Placed D e.outer owner) publicOps D e.site.rep a X₀ parent owner e.outer n.heap z ∧
      Origin D parent owner e.outer e.site.rep n.heap z ∧
      (send=true → Packet D n.heap ps (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧ Detached D n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr parent ∧
      ∃sib ys cm tab,z.tree=.fork sib (.leaf ys) cm tab ∧
      ∀ (p : Point), p∈UpperChain z.store → (∀q∈newlyVisible z.store (z.store.erase p),live q=true) →
        ∀ (take : Bool) (E : Routine 16 9),
          Decision D live step_ parent owner node e.outer (n.put 0 (.ptr (D.base p))) z sib ys cm tab p take E := by
  exact next_check e.site cacheState table .leaf source (by omega) counts old vis need
    (fun _ _ state => Rep.lower state e.leaf e.links)
    (fun _ _ state => e.frame.header_ state) absent

end Promote

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
