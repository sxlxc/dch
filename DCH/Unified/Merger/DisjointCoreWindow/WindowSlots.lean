module
public import DCH.Unified.Merger.DisjointCoreWindow.AfterDisconnect
public import DCH.Unified.Merger.DisjointCoreWindow.WingRead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open MergerBands

/-- The segment starting at the right guard is outside the splice. -/
def wingAffected (x : Data) (east : Bool) (v : Loc) (i : ℕ) :=
  (∃ z ∈ x.both, (OriginAt z true v ∨ OriginAt z false v) ∧ i = z.addr) ∨
  (east = false ∧ i ∈ hitList (x.archive (!v.side)) (x.segment v.side v)) ∨
  ∃ c ∈ wingCut x east v, i ∈ hitList (x.archive (!v.side)) c.edge

def endSlots (ws : List Word) := (ws.drop 4).take 2 ++ ws.drop 10

def windowResults (s : Store 54 10) :=
  (slotResults (fun i => s.reg (Fin.castAdd 18 (Fin.castAdd 18 i)))).drop 4 ++
  (slotResults (fun i => s.reg (Fin.castAdd 18 (Banks.right 18 18 i)))).drop 4 ++
  endSlots (slotResults (fun i => s.reg (Banks.right 36 18 i)))

theorem end_subset (ws : List Word) : endSlots ws ⊆ ws := by
  intro w m
  rcases List.mem_append.mp m with e|e
  · exact List.mem_of_mem_drop (List.mem_of_mem_take e)
  exact List.mem_of_mem_drop e

variable {x : Data} {r : ℕ} {h g : Heap} {tab : IncidentTable} {lo p hi : Loc}

theorem wing_exact (live : LiveGraph x r h g tab) {v : Loc} (m : v ∈ x.all) (east : Bool) (i : ℕ) :
    i ∈ (wingHits x east v).read ↔
      ∃ c ∈ wingCut x east v, i ∈ hitList (x.archive (!v.side)) c.edge := by
  obtain ⟨d,mv⟩ : ∃ d, v ∈ x.lane d :=
    (List.mem_append.mp m).elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
  unfold wingHits cutSlots
  rw [lane_side live.graph mv]
  cases e : wingCut x east v with
  | none => simp [HitSites.blank]
  | some c =>
    simpa using (live.hits.shortcut d c (wing_mem live.graph mv east e)).mem_iff (a:=i)

theorem start_exact (live : LiveGraph x r h g tab) (m : lo ∈ x.all) (i : ℕ) :
    Word.ptr i ∈ (slotValues (tab lo) (wingHits x false lo)).drop 4 ↔
      wingAffected x false lo i := by
  obtain ⟨d,mv⟩ : ∃ d, lo ∈ x.lane d :=
    (List.mem_append.mp m).elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
  have md : lo ∈ x.lane lo.side := by rw [lane_side live.graph mv];exact mv
  let c := wingHits x false lo
  let l := (tab lo).hitSites
  change Word.ptr i ∈ optPtr (Origins.get (tab lo) true) :: optPtr (Origins.get (tab lo) false) ::
    ([optPtr (l 0),optPtr (l 1),optPtr (l 2),optPtr (l 3)] ++
    [optPtr (c 0),optPtr (c 1),optPtr (c 2),optPtr (c 3)]) ↔ _
  have opt (u : Option ℕ) : Word.ptr i = optPtr u ↔ u = some i := by
    cases u <;> simp [optPtr,eq_comm]
  rw [List.mem_cons,List.mem_cons,List.mem_append,hitWords,hitWords,opt,opt,
    live.origins _ m true i,live.origins _ m false i]
  unfold c l
  rw [(live.hits.segment _ _ md).mem_iff,wing_exact live m,wingAffected]
  grind

theorem end_exact (live : LiveGraph x r h g tab) (m : hi ∈ x.all) (i : ℕ) :
    Word.ptr i ∈ endSlots (slotValues (tab hi) (wingHits x true hi)) ↔ wingAffected x true hi i := by
  let c := wingHits x true hi
  change Word.ptr i ∈ optPtr (Origins.get (tab hi) true) :: optPtr (Origins.get (tab hi) false) ::
    [optPtr (c 0),optPtr (c 1),optPtr (c 2),optPtr (c 3)] ↔ _
  have opt (u : Option ℕ) : Word.ptr i = optPtr u ↔ u = some i := by
    cases u <;> simp [optPtr,eq_comm]
  rw [List.mem_cons,List.mem_cons,hitWords,opt,opt,live.origins _ m true i,live.origins _ m false i]
  unfold c
  rw [wing_exact live m,wingAffected]
  grind

theorem window_exact (live : LiveGraph x r h g tab) (ml : lo ∈ x.all) (mp : p ∈ x.all)
    (mh : hi ∈ x.all) {s : Store 54 10}
    (words : siteResults s = slotValues (tab lo) (wingHits x false lo) ++
      slotValues (tab p) (shortcutHits x p) ++ slotValues (tab hi) (wingHits x true hi)) (i : ℕ) :
    Word.ptr i ∈ windowResults s ↔ wingAffected x false lo i ∨ affected x p i ∨ wingAffected x true hi i := by
  unfold siteResults at words
  obtain ⟨pair,right⟩ := List.append_inj words rfl
  obtain ⟨left,center⟩ := List.append_inj pair rfl
  rw [windowResults,left,center,right,List.mem_append,List.mem_append,start_exact live ml,
    slot_exact live mp,end_exact live mh,or_assoc]

end DCH.Unified.Merger.DisjointCoreWindow
