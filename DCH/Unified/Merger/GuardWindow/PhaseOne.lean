module

public import DCH.Unified.Merger.GuardWindow.Split
public import DCH.Unified.Merger.PhysMergerWindow.Apply
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicApply Cut

def buildPhaseOneSitesRoutine : Routine (ApplyRegs+16) 10 :=
  Banks.join applyShortcutsRoutine partition 8

def discarded (e : Update.Edit) :=
  retireCenterAddr e.c1 (centerSurvived e.c0 e.c1 e.c2 e.patch)

/-- The live site headers double as the initial worklist. Their half-open
patch ranges are in slots 6 and 7. Slots 3 and 4 still point at the old
splitter and its history. An empty range needs no special node. -/
theorem buildPhaseOneSitesRoutine_runs {s : Store ApplyRegs 10} {e : Update.Edit}
    {pool : Finset Point} {bs : List Cut.Boundary} {L : List Point}
    (x : Fin 16 → Word) (z : Word) (ready : e.Ready pool s)
    (path : Path (e.heap s.heap) z bs) (nd : (bs.map Cut.Boundary.addr).Nodup)
    (dis : List.Disjoint (bs.map Cut.Boundary.addr) (e.patch.map Prod.fst))
    (src : x 0 = patchNextWord e.patch) (site : x 1 = first z bs)
    (endp : x 3 = z) (nil : x 8 = .nil)
    (small : bs.length ≤ 24) (patch : e.patch.length ≤ L.length+2) :
    ∃ t, buildPhaseOneSitesRoutine.Runs (Banks.store s.reg x s.heap) t
        (applyLinearConst*(L.length+3)+7*L.length+544) s.size ∧
      t.heap = populate (e.heap s.heap) e.patch bs ∧
      Worklist t.heap e.patch bs ∧
      t.heap.keys = (s.heap.keys \ (discarded e).toList.toFinset) \ e.retired.toFinset ∧
      PatchListRows t.heap (patchNextWord e.patch) e.patch ∧
      t.reg (Banks.right ApplyRegs 16 0) = patchNextWord (remaining e.patch bs) ∧
      t.reg (Banks.right ApplyRegs 16 1) = z ∧
      ∀ᶠ param in levels, Update.Applied e s.heap (e.heap s.heap) param := by
  obtain ⟨u,go,eq,geom⟩ := applyShortcutsRoutine_sound pool s e.patch e.c0 e.c1 e.c2
    e.retired e.hdr ready.points ready.candidates ready.first ready.old ready.header ready.left
    ready.mid ready.right ready.rows ready.unique ready.owns ready.dis ready.away ready.outside ready.bound
  change u.heap = e.heap s.heap at eq
  obtain ⟨v,run,out,cur,last⟩ := partition_runs (s:=⟨x,e.heap s.heap⟩)
    ready.roof path nd dis src site endp nil
  have part : partition.Runs ⟨x,u.heap⟩ v (7*e.patch.length+22*bs.length+1) u.size := by
    rw [Store.size,eq]; exact run
  obtain ⟨list,keys⟩ := populated (xs:=e.patch) path nd
  change v.heap = populate (e.heap s.heap) e.patch bs at out
  have pay := Nat.mul_le_mul_left applyLinearConst
    (show e.patch.length+1 ≤ L.length+3 by omega)
  refine ⟨_,(Banks.runs 8 go part).mono (by omega) (max_le le_rfl go.output_size),
    out,out.symm ▸ list,?_,?_,(Banks.right_reg ..).trans cur,(Banks.right_reg ..).trans last,?_⟩
  · change v.heap.keys = _
    rw [out,keys,Update.Edit.heap,applyResultHeap,clipRoofHeap_keys,retireCenterHeap_keys,
      patchMarkedHeap_keys];rfl
  · change PatchListRows v.heap _ _
    rw [out]
    generalize fixed : e.heap s.heap = h
    have roof := ready.roof
    rw [fixed] at roof
    clear fixed
    suffices ∀ (ys : Entries) (f : Rows 10) (ads : List Cut.Boundary),
        List.Disjoint (ads.map Cut.Boundary.addr) (e.patch.map Prod.fst) →
        PatchListRows f (patchNextWord e.patch) e.patch →
        PatchListRows (populate f ys ads) (patchNextWord e.patch) e.patch from
      this _ _ _ dis roof
    intro ys f ads
    induction ads generalizing ys f with
    | nil => exact fun _ a => a
    | cons b bs ih =>
      intro away full
      exact ih _ _ (fun _ m n => away (.tail _ m) n)
        (preserveRows full (fun m => away List.mem_cons_self m) _)
  rw [← eq];exact geom

theorem compressed_columns (xs : List OwnedPoint) :
    (clipRoofSym xs).length ≤ 3*xs.length+2 := by
  have proj (x : OwnedPoint) : (endpointProjection x).length ≤ 1 := by
    unfold endpointProjection;split <;> simp
  have vertex (x : OwnedPoint) : (vertexNode x).length ≤ 1 := by
    unfold vertexNode;split <;> simp
  have edges (x y : OwnedPoint) : (edgeNodes x y).length ≤ 2 := by
    unfold edgeNodes;split <;> (try split_ifs) <;> simp
  have bound (ys : List OwnedPoint) : (clipEdgesSym ys).length ≤ 3*ys.length := by
    induction ys with
    | nil => simp [clipEdgesSym]
    | cons a ys ih =>
      have := vertex a
      cases ys with
      | nil => rw [clipEdgesSym];simp;omega
      | cons b ys =>
        have := edges a b
        rw [clipEdgesSym,List.length_append,List.length_append,List.length_cons];omega
  cases xs with
  | nil => simp [clipRoofSym]
  | cons a ys =>
    have := bound (a::ys)
    have := proj a
    rw [clipRoofSym,List.length_append,List.length_append]
    cases (a::ys).getLast? with
    | none => simp only [Option.elim_none,List.length_nil];omega
    | some x => have := proj x;simp only [Option.elim_some];omega

end DCH.Unified.Merger.GuardWindow
