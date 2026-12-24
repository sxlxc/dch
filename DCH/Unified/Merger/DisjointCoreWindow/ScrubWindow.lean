module
public import DCH.Unified.Merger.DisjointCoreWindow.ScrubBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath Scrubbing

def scrubWindowIndicesRoutine : Routine R_win 10 := (Scrubbing.run.toRoutine 0).bank spare

structure Scrubbed (s t : Store R_win 10) (h g : Heap) (kind : KindAt) (dest : Targets) : Prop where
  keys : g.keys = h.keys
  saved : ∀ i : Port, 3 ≤ i.val → (windowBank t).reg i = (windowBank s).reg i
  selection : ∀ i, selected t i ↔ selected s i
  other : ∀ i, kind i = none → g.lookup i = h.lookup i
  read : ∀ i r, h.lookup i = some r →
    g.lookup i = some (if Word.ptr i ∈ jobs.map dest then
      edited kind (sitePorts.map (windowBank s).reg) i r else r)

variable {s t : Store R_win 10} {h g f : Heap} {kind : KindAt} {dest : Targets}

theorem scrubWindowIndicesRoutine_runs (sp : Split s.heap h f)
    (paths : ∀ q ∈ jobs, Scrubbing.Ready (windowBank s) h kind dest q) :
    ∃ t g, scrubWindowIndicesRoutine.Runs s t 54797 s.size ∧ Split t.heap g f ∧
      Scrubbed s t h g kind dest := by
  obtain ⟨v,g,ev,part,out⟩ := run_exec sp paths
  have raw := (FingerTree24Mut.Step.sound _ 0 ev).1
  rw [price.2,Nat.add_zero] at raw
  let ext := s.extra (R:=124) (K:=spare)
  have call := (Scrubbing.run.toRoutine 0).bank_runs ext (raw.mono price.1 le_rfl)
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at call
  let t : Store R_win 10 := v.extend ext
  have eq : windowBank t = v := Store.base_extend ..
  have save (i : Port) (hi : 3 ≤ i.val) : (windowBank t).reg i = (windowBank s).reg i := by
    rw [eq,out.regs i (by intro e;rw [e] at hi;contradiction) (by intro e;rw [e] at hi;contradiction)]
    exact Function.update_of_ne (by intro e;rw [e] at hi;contradiction) ..
  have keep : sitePorts.map (windowBank t).reg = sitePorts.map (windowBank s).reg :=
    List.map_congr_left fun i m => save i (le_trans (by decide) (ports_safe i m))
  refine ⟨t,g,call,part,out.keys,save,?_,out.same,?_⟩
  · intro i;rw [← port_selection,← port_selection,keep]
  intro i r lk
  have rd := out.read i r lk
  rw [← out.regs.ports,← eq,keep] at rd
  exact rd

def CleanUnlessVisited (s : Store R_win 10) (dest : Targets) (i : ℕ) (r : Row) (cut : Bool) :=
  ∀ j ∈ siteFields cut, ∀ a, r j = .ptr a → selected s a → Word.ptr i ∈ jobs.map dest

theorem Scrubbed.index (out : Scrubbed s t h g kind dest) {i : ℕ} {r : Row} {cut : Bool}
    (rd : h.lookup i = some r) (tag : kind i = some cut)
    (slots : ∀ j ∈ siteFields cut, ∃ a, r j = optPtr a)
    (cover : CleanUnlessVisited s dest i r cut) :
    g.lookup i = some (cleaned (sitePorts.map (windowBank s).reg) (siteFields cut) r) := by
  rw [out.read _ _ rd]
  split
  · rw [edited,tag];rfl
  next miss =>
    congr 1
    funext j
    by_cases m : j ∈ siteFields cut
    · obtain ⟨_|a,eq⟩ := slots j m
      · simp [cleaned,m,eq,optPtr,clean]
      have absent : ¬ selected s a := fun p => miss (cover _ m _ eq p)
      simp [cleaned,m,eq,optPtr,clean,port_selection,absent]
    simp [cleaned,m]

end DCH.Unified.Merger.DisjointCoreWindow
