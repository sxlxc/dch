module

public import DCH.Hull.ChartBucketRisePatchPlateRefresh
import Mathlib.Tactic

/-! Prove that all mutable historical records are newly allocated by the actual arena-tracked refresh, including in the presence of arbitrary protected rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


open PageSeekMachine (kept_keys)
open NavigationBuildMachine (wrapRow emit states emit_runs)
open PairPage (identical)
variable {base : Rows 4} {A B : Finset ℕ} {p : Ports}
    {src dst : Item α→Ports→ℕ→Prop} {st : Sentinels.Symbolic.RecordKeys.Store α}
    {side lo hi : ℕ}

open NavigationBuildMachine (Bounds)
open PageCollectMachine (items)
open BTree.Addressed.DirectoryMachine (Stored)
open NavigationTraversal (Canonical)
open QueryPageMachine (directory)
variable {root : ℕ}

variable {xs : List ℕ}

theorem plate_protected (s : NavigationProtectedRefresh.Mem)
    (old : Stored (fun c => addr c.data) (Arena.clearedRows (Arena.project s.heap) xs) (directory st.dir) root)
    (ptr : s.reg (Arena.port (0 : Fin 41))=.ptr root) (arity : s.reg (Arena.port (40 : Fin 41))=.scalar (st.arity:ℝ))
    (canon : Canonical st.dir)
    (bounds : ∀e∈PageCollectMachine.items st.dir,Bounds addr slot fb tag base e)
    (keep : Kept base (Arena.clearedRows (Arena.project s.heap) xs))
    (live : xs.toFinset⊆s.heap.keys) (above : ∀i∈xs,∃j∈s.heap.keys,j∉xs ∧ i<j)
    (blank : s.reg (Arena.head 41)=.nil) (zero : s.reg (Arena.null 41)=.nil)
    {after time peak} (call : NavigationProtectedRefresh.program.Runs s after time peak) :
    ∃p A side lo hi,after.reg (Arena.port (0 : Fin 41))=.ptr lo ∧
      after.reg (Arena.port (21 : Fin 41))=.ptr hi ∧ after.reg (Arena.port (22 : Fin 41))=.ptr side ∧
      Plate addr (Pin addr slot fb tag base) (Arena.project after.heap) st p A side lo hi ∧
      sideArea A side lo hi ⊆ after.heap.keys\s.heap.keys := by
  let a := NavigationArena.viewState s
  let local_ := NavigationFrame.hide a xs
  obtain ⟨m,_,_,_,refresh,_⟩ := NavigationRefresh.refresh_runs addr slot local_ st old ptr arity canon
    (fun e he => (bounds _ he).mono keep)
  obtain ⟨p,A,side,lo,hi,left,right,dest,plate,off⟩ := plate_refresh local_ old ptr arity canon bounds keep refresh
  have aa : a.heap.keys=s.heap.keys := Arena.project_keys _
  obtain ⟨b,run,reg,cleared,_⟩ := NavigationFrame.runs_region NavigationRefresh.program a xs
    NavigationArena.refresh_grows (aa ▸ live) (aa ▸ above) refresh
  obtain ⟨u,_,phase,eq,_⟩ := NavigationArena.track_runs NavigationRefresh.program
    NavigationArena.refresh_grows s blank zero run
  have proj : Arena.project u.heap=b.heap := congrArg PointerMachine.Store.heap eq
  have args (j : Fin 41) : u.reg (Arena.port j)=m.reg j :=
    (congrArg (fun z : NavigationRefresh.Mem => z.reg j) eq).trans (congrFun reg j)
  have edge : Arena.clearedRows (Arena.project u.heap) xs=m.heap :=
    (congrArg (fun h => Arena.clearedRows h xs) proj).trans cleared
  rw [PairPage.identical call phase]
  rw [←edge] at plate
  refine ⟨p,A,side,lo,hi,(args 0).trans left,(args 21).trans right,(args 22).trans dest,
    plate.mono (NavigationSpliceRepack.localKept _ _),?_⟩
  intro i hit
  have live₀ := plate.live hit
  rw [Arena.clearedRows_keys,Arena.project_keys] at live₀
  have outside := Finset.disjoint_left.mp off hit
  change i∉(Arena.clearedRows a.heap xs).keys at outside
  rw [Arena.clearedRows_keys,aa] at outside
  obtain ⟨live₁,away⟩ := Finset.mem_sdiff.mp live₀
  exact Finset.mem_sdiff.mpr ⟨live₁,fun bad => outside (Finset.mem_sdiff.mpr ⟨bad,away⟩)⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
