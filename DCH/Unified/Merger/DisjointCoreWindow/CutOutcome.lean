module
public import DCH.Unified.Merger.DisjointCoreWindow.CutWitness
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing
variable {s t : Store R_win 10} {x : Data} {r : ℕ} {a : Anchors} {lo hi : Loc}
  {core h f : Heap} {alive b : Bool} {B : Inputs} {params : Params} {view : SpliceView}
  {U : Finset Point} {c : Cut}

theorem scrub_eq (keep : ∀ i, t.reg (win i) = s.reg (win i)) : scrubCut t = scrubCut s := by
  have sel := keep_selected (s:=t) (v:=s) (fun i _ => keep i)
  have same : omitSite t = omitSite s := by funext q;cases q <;> simp [omitSite,sel]
  funext c
  rw [scrubCut,scrubCut,omitHits,omitHits,same]

theorem Ready.move (a₀ : Ready r x a lo hi s core)
    (keep : ∀ i, t.reg (win i) = s.reg (win i)) : Ready r x a lo hi t core := by
  have same (d) : cleanedCuts x t d = cleanedCuts x s d := by
    rw [cleanedCuts,cleanedCuts,scrub_eq keep]
  exact ⟨fun d => by rw [same];exact a₀.both d,fun d => by rw [same,same];exact a₀.sep d,
    (keep _).trans a₀.root,(keep _).trans a₀.left,(keep _).trans a₀.center,(keep _).trans a₀.right⟩

structure Clipped (r : ℕ) (x : Data) (b : Bool) (gone : Finset Cut)
    (s t : Store R_win 10) (core g : Heap) : Prop where
  survivors : Deck g r b (((x.cuts b).filter fun c => decide (c ∉ gone)).map (scrubCut s))
  opposite : Deck g r (!b) (cleanedCuts x s (!b))
  keys : t.heap.keys = s.heap.keys \ gone.biUnion (fun c => c.ids.toFinset)
  released : ∀ c ∈ gone, c.addr ∉ t.heap
  size : t.size + 3*gone.card = s.size
  regs : ∀ i, t.reg (win i) = s.reg (win i)
  away : ∀ i, i ≠ r → i ∉ (x.cuts b).flatMap Cut.ids → g.lookup i = core.lookup i
  unchanged : gone = ∅ → t.heap = s.heap

theorem retireMarked_runs (rd : Ready r x a lo hi s core) (part : Split s.heap core f)
    (graph : Graph x r h) (tst : TestCase x b a lo hi params B U view)
    (flag : alive = true ↔ FreshHit x b a params view)
    (bit : s.reg (markBank centerAliveReg) = .scalar (if alive then 1 else 0)) :
    ∃ t g, retireMarked.Runs s t 36 s.size ∧ Split t.heap g f ∧
      Clipped r x b (expired x params b U) s t core g := by
  have test := (proceed_iff rd bit).trans (tst.nonempty graph flag).symm
  by_cases yes : proceed (setup s) tests
  · obtain ⟨c,m⟩ := test.mp yes
    obtain ⟨mem,k,ev,off⟩ := Finset.mem_filter.mp m
    have mc := List.mem_toFinset.mp mem
    have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
    have owner := ((expires_iff tst.direction mp tst.old tst.valid mc ev).mp off).1
    have singleton : expired x params b U = {c} := by
      ext z
      rw [Finset.mem_singleton]
      exact ⟨fun n => Finset.card_le_one.mp
        (expired_card graph tst.direction mp tst.old tst.valid) z n c m,fun e => e ▸ m⟩
    obtain ⟨t,g,run,sp,deck,other,gone,sz,keys,regs,away⟩ :=
      queued_release (rd.move (setup_keep s)) part mc owner
    have nd := (List.nodup_cons.mp (rd.both b).unique).2
    rw [cleaned_addrs] at nd
    rw [singleton]
    rw [scrub_eq (setup_keep s),(List.Nodup.of_map _ nd).erase_eq_filter] at deck
    rw [cleanedCuts,scrub_eq (setup_keep s)] at other
    refine ⟨t,g,finish (gate_run yes run),sp,?_,other,?_,?_,?_,
      fun i => (regs i).trans (setup_keep s i),away,by simp⟩
    · have eq : (fun v : Cut => decide (v ∉ ({c} : Finset Cut))) = (fun v => v != c) := by
        funext v;apply Bool.eq_iff_iff.mpr;simp
      rw [eq];exact deck
    · change t.heap.keys = c.eraseKeys s.heap.keys at keys
      rw [keys];ext i;simp [Cut.eraseKeys,Cut.ids];tauto
    · simpa using gone
    rw [Finset.card_singleton];exact sz
  have empty := Finset.not_nonempty_iff_eq_empty.mp (mt test.mpr yes)
  rw [empty]
  refine ⟨setup s,core,finish (gate_skip yes),part,?_,rd.both _,?_,by simp,
    by rw [Finset.card_empty];rfl,setup_keep s,(fun _ _ _ => rfl),fun _ => rfl⟩
  · simpa [cleanedCuts] using rd.both b
  simp [setup,Store.put]

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
