module
public import DCH.Unified.Merger.TwoPhaseEngine.ChildCache
public import DCH.Unified.Merger.TwoPhaseEngine.GuardCursors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay Fusion
open scoped Classical

variable {s t u v : State} {base g : Heap} {y z : SiteData} {w bottom : Word}
  {S T : Finset Point} {H : Finset Shortcut} {j : Job S T H} {js : List (Job S T H)}
  {done : List SiteData} {l r : ColumnRay.Shot} {i n : ℕ} {x : Data}
  {sd : Bool} {τ : Params} {c : PointCertificate S T H}

theorem Fork.frames (fork : Fork s t j w g n i l r)
    (pre : Layout base s (j::js) done bottom) (reg : v.reg = t.reg)
    (land : Landed x (!sd) τ c t.heap l r v.heap)
    (west : Written v.heap l true y) (east : Written v.heap r false z)
    (go : swapTop.Runs v u 9 v.size) :
    OpenHandle u.heap l ∧ OpenHandle u.heap r ∧
    (∀ k ∈ descriptors j.z, u.heap.lookup k = s.heap.lookup k) ∧
    u.heap.lookup l.line.addr = v.heap.lookup l.line.addr ∧
    u.heap.lookup r.line.addr = v.heap.lookup r.line.addr := by
  obtain ⟨_,_,chg,_⟩ := fork.swapped reg west east go
  obtain ⟨ya,za,_⟩ := west.headers east
  rw [ya,za] at chg
  obtain ⟨⟨_,part,keys⟩,nd,_⟩ := pre
  obtain ⟨_,_,_,br,_,_,_,_,_,hdr,sp⟩ := fork
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons,List.flatMap_append] at old
  obtain ⟨core,same⟩ := old.parent hdr sp
  have fresh := br.allocation.region core
  have uniq := (List.nodup_append.mp fresh.unique).1
  rw [freshRows,List.append_assoc (l.cells true ++ r.cells false)] at uniq
  obtain ⟨dist,_,sep⟩ := List.nodup_append.mp uniq
  obtain ⟨⟨_,one,two⟩,_⟩ := land
  have keep (k) (m : k ∉ l.cells true ++ r.cells false) : u.heap.lookup k = t.heap.lookup k := by
    obtain ⟨a,b⟩ := not_or.mp (mt List.mem_append.mpr m)
    rw [chg.read (fun hit => m (by simp [Shot.cells] at hit ⊢;tauto)),two.read b,one.read a]
  refine ⟨⟨br.handleL.1,?_,br.handleL.2.2⟩,⟨br.handleR.1,?_,br.handleR.2.2⟩,?_,?_,?_⟩
  · intro k row lk
    rw [keep k (fun m => sep _ m _ (List.mem_append_left _
      (Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)))) rfl)]
    exact br.handleL.2.1 _ _ lk
  · intro k row lk
    rw [keep k (fun m => sep _ m _ (List.mem_append_right _
      (Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)))) rfl)]
    exact br.handleR.2.1 _ _ lk
  · intro k m
    have mem := (core.domain k).mpr (.inl (List.mem_append_left _ m))
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp mem
    rw [keep k (fun h => br.off k h mem),br.sub _ _ lk,←lk,same _ (List.mem_append_left _ m)]
  · apply chg.read
    simp only [Shot.cells,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,
      List.not_mem_nil,or_false,not_or] at dist ⊢
    grind
  apply chg.read
  simp only [Shot.cells,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,
    List.not_mem_nil,or_false,not_or] at dist ⊢
  grind

end DCH.Unified.Merger.TwoPhaseEngine.Refine
