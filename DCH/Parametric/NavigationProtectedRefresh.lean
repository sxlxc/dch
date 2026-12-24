module

public import DCH.Parametric.NavigationArena
import Mathlib.Tactic

/-! Build a new resident navigation arena while an independent set of
old routing rows stays live. The resulting structural proof holds on
the heap with those old rows removed, permitting physical retirement. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationProtectedRefresh
open PointerMachine HeapFrame Arena
open BTree.Addressed.DirectoryMachine
open PageEditMachine (Kept)
open PageCollectMachine (items)
open scoped Classical

abbrev Mem := Arena.Mem 41 4
def program := Arena.program NavigationRefresh.program

theorem cleared_keys (h : Rows F) (xs : List ℕ) : (Arena.clearedRows h xs).keys=h.keys\xs.toFinset := by
  ext i
  simp only [Finset.mem_sdiff,List.mem_toFinset,Finmap.mem_keys,← Finmap.lookup_isSome,Arena.clearedRows_lookup]
  by_cases hi : i∈xs <;> simp [hi]

theorem physical_rows {h k : Rows 6} (keep : Kept (Arena.project h) (Arena.project k))
    (same : ∀ i∈h.keys,Arena.metadata k i=Arena.metadata h i) :
    ∀i r,h.lookup i=some r → k.lookup i=some r := by
  intro i r rd
  have before : (Arena.project h).lookup i=some (Arena.dataFields r) := by simp [Arena.project_lookup,rd]
  have meta_ := same i (Finmap.mem_of_lookup_eq_some rd)
  have copied := keep _ _ before
  calc
    k.lookup i=(RecordFields.heap (Arena.metadata k) (Arena.project k)).lookup i := congrArg _ (Arena.heap_project k).symm
    _=(RecordFields.heap (Arena.metadata h) (Arena.project h)).lookup i := by simp only [RecordFields.lookup,copied,before,meta_]
    _=some r := (congrArg _ (Arena.heap_project h)).trans rd

theorem build_runs {α : Type} (addr slot : α→ℕ) (s : Mem) (store : RecordKeys.Store α) (xs : List ℕ) {fb tag root}
    (old : Stored (fun c => addr c.data) (Arena.clearedRows (Arena.project s.heap) xs) (QueryPageMachine.directory store.dir) root)
    (ptr : s.reg (port (0 : Fin 41))=.ptr root) (arity : s.reg (port (40 : Fin 41))=.scalar (store.arity:ℝ))
    (canon : NavigationTraversal.Canonical store.dir)
    (bounds : ∀e∈items store.dir,NavigationBuildMachine.Bounds addr slot fb tag (Arena.clearedRows (Arena.project s.heap) xs) e)
    (live : xs.toFinset⊆s.heap.keys) (above : ∀i∈xs,∃j∈s.heap.keys,j∉xs ∧ i<j)
    (blank : s.reg (head 41)=.nil) (zero : s.reg (null 41)=.nil) :
    let n := NavigationTraversal.count store.dir
    ∃ u ns side lo hi, program.Runs s u (18*(236*n+117)) (s.size+4+6*n) ∧ u.reg (port (0 : Fin 41))=.ptr lo ∧
      u.reg (port (21 : Fin 41))=.ptr hi ∧ u.reg (port (22 : Fin 41))=.ptr side ∧
      NavigationSidecar.At addr slot fb tag (Arena.clearedRows (Arena.project u.heap) xs) store side lo hi ∧
      Managed u.heap ns ∧ ns.toFinset=u.heap.keys\s.heap.keys ∧ u.reg (head 41)=front ns .nil ∧ u.reg (null 41)=.nil ∧
      (∀i row,s.heap.lookup i=some row → u.heap.lookup i=some row) ∧ u.size≤s.size+4+6*n := by
  let n := NavigationTraversal.count store.dir
  let a := NavigationArena.viewState s
  let local_ := NavigationFrame.hide a xs
  obtain ⟨m,side,lo,hi,refresh,left,right,pub,rep,keep,sz⟩ := NavigationRefresh.refresh_runs addr slot local_ store old ptr arity canon bounds
  have aa : a.heap.keys=s.heap.keys := Arena.project_keys _
  obtain ⟨b,run,reg,cleared,preserved,size⟩ := NavigationFrame.runs_region NavigationRefresh.program a xs
    NavigationArena.refresh_grows (aa ▸ live) (aa ▸ above) refresh
  obtain ⟨u,ns,phase,eq,managed,names,hd,nul,meta_⟩ := NavigationArena.track_runs NavigationRefresh.program
    NavigationArena.refresh_grows s blank zero run
  have proj : Arena.project u.heap=b.heap := congrArg PointerMachine.Store.heap eq
  have args (j : Fin 41) : u.reg (port j)=m.reg j := (congrArg (fun z : NavigationRefresh.Mem => z.reg j) eq).trans (congrFun reg j)
  have edge : Arena.clearedRows (Arena.project u.heap) xs=m.heap := (congrArg (fun h => Arena.clearedRows h xs) proj).trans cleared
  have kept : Kept a.heap b.heap := by
    intro i r read
    by_cases mem : i∈xs
    · exact (preserved i mem).trans read
    · have in_ : local_.heap.lookup i=some r := by
        change (Arena.clearedRows a.heap xs).lookup i=some r;rw [Arena.clearedRows_lookup,ite_eq_right mem,read]
      have out := keep i r in_
      rw [← cleared,Arena.clearedRows_lookup,ite_eq_right mem] at out;exact out
  have ls : local_.size+xs.toFinset.card=s.size := by
    change (Arena.clearedRows a.heap xs).keys.card+_=s.heap.keys.card
    rw [cleared_keys,aa,Finset.card_sdiff_of_subset live];have := Finset.card_le_card live;omega
  have us : u.size=b.size := by simpa only [PointerMachine.Store.size,Arena.project_keys] using congrArg Finset.card (congrArg Finmap.keys proj)
  refine ⟨u,ns,side,lo,hi,phase.mono le_rfl ?_,(args 0).trans left,(args 21).trans right,(args 22).trans pub,
    edge ▸ rep,managed,names,hd,nul,physical_rows (proj ▸ kept) meta_,?_⟩
  · change local_.size+4+6*n+xs.toFinset.card≤s.size+4+6*n;omega
  · change m.size≤local_.size+4+6*n at sz;change u.size≤s.size+4+6*n;omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationProtectedRefresh
