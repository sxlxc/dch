module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanEvents
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact OracleArray
variable {a b u : State} {p d : ColumnRay.Shot} {sl sr : Slice (SiteInput S)} {k : ℕ}

theorem Fork.flagged_contains (fork : Fork s t j w g n i l r)
    (inc : Seed.Contains h (g.erase j.z.addr)) :
    Seed.Contains h (flagged l r t.heap) := by
  obtain ⟨_,_,_,br,_⟩ := fork
  intro k row lk
  have rd := inc _ _ lk
  have ne (p) (m : p ∈ l.cells true ++ r.cells false) : k ≠ p := by
    rintro rfl;exact br.off _ m (Finmap.mem_of_lookup_eq_some rd)
  rw [flagged,Finmap.lookup_insert_of_ne _ (ne _ (by simp [Shot.cells])),
    Finmap.lookup_insert_of_ne _ (ne _ (by simp [Shot.cells]))]
  exact br.sub _ _ rd

def Outside (base : Heap) (l : ColumnRay.Shot) :=
  l.site.addr ∉ base ∧ ∀ i ∈ l.site.storage, i ∉ base

theorem Walked.keep (walk : Walked s u l p τ sl k) (free : Outside base l)
    (inc : Seed.Contains base s.heap) : Seed.Contains base u.heap := by
  obtain ⟨_,part,trim⟩ := walk.trimmed
  have eq : p.site.addr = l.site.addr := by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := trim.update
    rfl
  intro i row lk
  have m := Finmap.mem_of_lookup_eq_some lk
  have rd := inc _ _ lk
  rw [part.eq,Finmap.lookup_union_right (fun bad => free.2 _ bad m)] at rd
  exact (swapSplit trim.frame).read ((Finmap.lookup_insert_of_ne _
    (show i ≠ p.site.addr from fun e => free.1 ((e.trans eq) ▸ m))).trans rd)

theorem Walked.head {dir : Bool} (walk : Walked (aimCut s a b dir) u l p τ sl k) :
    saved u (Emit.source 3) = saved s (Emit.source 3) := by
  obtain ⟨_,_,trim⟩ := walk.trimmed
  rw [trim.bank]
  simp (disch := apply Fusion.slots_ne;decide) only [Fusion.reg_saved,Phase.ready,aimCut,
    Store.put,Function.update_of_ne]

theorem Deleted.preserve (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom)
    (hp : b.heap = flagged l r t.heap) :
    Seed.Contains base u.heap ∧ saved u (Emit.source 3) = saved s (Emit.source 3) := by
  obtain ⟨⟨o,part,keys⟩,nd,_⟩ := layout
  obtain ⟨_,pop,bank,br,_,_,_,_,_,hdr,sp⟩ := id fork
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons,List.flatMap_append] at old
  have core := (old.parent hdr sp).1
  have fresh := br.allocation.region core
  have free (i) (m : i ∈ freshRows l r) : i ∉ base := fresh.free _ (List.mem_append_left _ m)
  have left : Outside base l := ⟨free _ (by simp [freshRows,Shot.cells]),
    fun _ m => free _ (by simp [freshRows,Finmap.mem_keys,m])⟩
  have right : Outside base r := ⟨free _ (by simp [freshRows,Shot.cells]),
    fun _ m => free _ (by simp [freshRows,Finmap.mem_keys,m])⟩
  obtain ⟨v,_,_,first,second⟩ := cut.both
  refine ⟨second.keep right (first.keep left ?_),?_⟩
  · change Seed.Contains base b.heap
    rw [hp]
    exact fork.flagged_contains core.keep
  rw [second.head]
  have same : saved (advanceChild v) = saved v := by
    funext i;simp [advanceChild,Fusion.reg_saved,Store.put,apart]
  rw [same,first.head]
  have eq : saved (stashHead (reload t b)) (Emit.source 3) = saved t (Emit.source 3) := by
    simp (disch := apply Fusion.slots_ne;decide) only [Fusion.reg_saved,stashHead,Store.put,
      Function.update_of_ne,reload]
  rw [eq]
  rw [bank,pop]
  simp (disch := apply Fusion.slots_ne;decide) only [Fusion.reg_saved,Phase.ready,Store.put,
    Function.update_of_ne]

end DCH.Unified.Merger.TwoPhaseEngine.Refine
