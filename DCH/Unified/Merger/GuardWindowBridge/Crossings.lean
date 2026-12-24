module

public import DCH.Unified.Merger.GuardWindowBridge.Partition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicApply Cut

/-- Slot seven is the exclusive stop, also the next site's first row.
Slot six is the left endpoint of a strict crossing, or nil. Both sites
share this descriptor. No patch cell changes ownership during the scan. -/
def splitPatchCrossingsRoutine : CertRefine.Program := .seq 8 (rClear 2) Crossing.loop

theorem splitPatchCrossingsRoutine_runs {s : Mem} {e : Update.Edit} {initial : Rows 10}
    {bs : List Cut.Boundary} {L : List Point} {z : Word}
    (rows : PatchListRows s.heap (patchNextWord e.patch) e.patch)
    (order : e.patch.Pairwise (fun a b => a.2.pt.1 < b.2.pt.1))
    (path : Path s.heap z bs) (ord : bs.Pairwise (fun a b => a.x ≤ b.x))
    (nd : (bs.map Cut.Boundary.addr).Nodup)
    (dis : List.Disjoint (bs.map Cut.Boundary.addr) (e.patch.map Prod.fst))
    (cur : s.reg 0 = patchNextWord e.patch) (site : s.reg 1 = first z bs)
    (endp : s.reg 3 = z) (nil : s.reg 8 = .nil)
    (small : bs.length ≤ 24) (patch : e.patch.length ≤ L.length+2)
    (applied : ∀ᶠ param in levels, Update.Applied e initial s.heap param) :
    ∃ t, splitPatchCrossingsRoutine.Runs s t (12*L.length+627) s.size ∧
      t.heap.keys = s.heap.keys ∧ t.reg 0 = patchNextWord (remaining e.patch bs) ∧
      (chunks e.patch bs).flatten ++ remaining e.patch bs = e.patch ∧
      (∀ i ∉ bs.map Cut.Boundary.addr, t.heap.lookup i = s.heap.lookup i) ∧
      (∀ b ∈ bs, ∃ r, t.heap.lookup b.addr = some r ∧
        r 7 = patchNextWord (rest b.x e.patch) ∧
        (∀ i j, (r 6 = .ptr i ∧ r 7 = .ptr j) ↔ Crossing.SpansEdge e.patch b.x i j) ∧
        ∀ k, k ≠ 6 → k ≠ 7 → r k = b.row k) ∧
      ∀ᶠ param in levels, Update.Applied e initial t.heap param := by
  obtain ⟨t,run,keys,out,same,hit⟩ := Crossing.loop_runs
    (s:=s.put 2 .nil) (past:=[]) (xs:=e.patch) rows path nd dis
    (by simp +decide [Store.put,cur]) (by simp [Store.put,Crossing.previous,patchNextWord])
    (by simp +decide [Store.put,site]) (by simp +decide [Store.put,endp])
    (by simp +decide [Store.put,nil]) (by simp) ord
  refine ⟨t,(Routine.seq_runs 8 (rClear_runs s 2) run).mono (by omega)
    (max_le le_rfl le_rfl),keys,out,(Cut.cover ..).1,same,?_,?_⟩
  · intro b m
    exact ⟨_,hit b m,Function.update_self ..,Crossing.exact_pair order,
      fun k u v => by simp [Crossing.stamp,u,v]⟩
  apply applied.mono
  intro param a S T U H c K addr val ok shr inj pts l m r
  have dec : decodeMarkedPatch param (decodeShortcutWord H addr) t.heap e.patch =
      decodeMarkedPatch param (decodeShortcutWord H addr) s.heap e.patch := by
    apply List.map_congr_left
    intro x mem
    rw [same _ (fun k => dis k (List.mem_map_of_mem mem))]
    rfl
  dsimp only
  rw [keys,dec]
  exact a S T U H c K addr val ok shr inj pts l m r

/-- The clipped height recovered from the marked samples agrees on
every subinterval, including subintervals without any original vertex. -/
theorem restricted_roof {e : Update.Edit} {h g : Rows 10} {t : Params}
    (run : Update.Applied e h g t) (S T U : Finset Point) (H : Finset Shortcut)
    (c : ApplyShortcuts.Cursor) (L : List Point) (addr : Shortcut → ℕ)
    (rep : ApplyShortcuts.Rep S T H c.chain) (valid : (c.view L).Valid T U)
    (shrink : upperClosure U ⊆ upperClosure T)
    (inj : ∀ x ∈ H, ∀ y ∈ H, addr x = addr y → x = y)
    (pts : e.patch.map (fun x => x.2.eval t) = (c.view L).patch)
    (l : CandMatchesAt t addr e.c0 (c.owners L).left)
    (m : CandMatchesAt t addr e.c1 (c.owners L).center)
    (r : CandMatchesAt t addr e.c2 (c.owners L).right)
    {a b : ℝ} (span : ∀ x ∈ Set.Icc a b, Overlay.Spans (c.view L).patch x) :
    let samples := Overlay.allCutSamples (decodeMarkedPatch t (decodeShortcutWord H addr) g e.patch)
    let kept := SpliceView.retain H (ApplyShortcuts.apply c L).discard
    Set.EqOn (Overlay.roof (DCH.Scan.build samples).1)
      (Overlay.roof (UpperChain (Overlay.discretize U kept))) (Set.Icc a b) := by
  obtain ⟨_,_,roof,_,_,_,_,eq,_⟩ := run S T U H c L addr rep valid shrink inj pts l m r
  intro samples kept x hx
  unfold samples
  rw [roof]
  exact eq _ (span x hx)

end DCH.Unified.Merger.GuardWindowBridge
