module
public import DCH.Unified.Merger.DisjointCoreWindow.ScrubPath
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open FingerTree24Mut (Step)
open ArchivePath
namespace Scrubbing

abbrev Targets := Job → Word
def Stable (s t : State) := ∀ j : Port, j ≠ 1 → j ≠ 2 → t.reg j = s.reg j

structure Ready (s : State) (h : Heap) (kind : KindAt) (dest : Targets) (q : Job) : Prop where
  high : 5 ≤ q.port.val
  path : Route h kind (s.reg 4) (s.reg q.port) q.path (dest q)
  target : dest q = .nil ∨ ∃ i ∈ h, dest q = .ptr i ∧ kind i = some q.cut

def edited (kind : KindAt) (ws : List Word) (i : ℕ) (r : Row) :=
  cleaned ws (siteFields ((kind i).getD false)) r

structure Effect (s t : State) (h g : Heap) (kind : KindAt) (dest : Targets)
    (qs : List Job) : Prop where
  regs : Stable s t
  keys : g.keys = h.keys
  same : ∀ i, kind i = none → g.lookup i = h.lookup i
  read : ∀ i r, h.lookup i = some r →
    g.lookup i = some (if Word.ptr i ∈ qs.map dest then edited kind (sitePorts.map s.reg) i r else r)

variable {s t u : State} {h g f k : Heap} {kind : KindAt} {dest : Targets} {q : Job} {qs : List Job}

theorem Stable.ports (a : Stable s t) : sitePorts.map t.reg = sitePorts.map s.reg := by
  apply List.map_congr_left
  intro j m
  have := ports_safe j m
  exact a j (by intro eq;rw [eq] at this;contradiction) (by intro eq;rw [eq] at this;contradiction)

theorem Ready.move (a : Ready s h kind dest q) (b : Effect s t h g kind dest qs) :
    Ready t g kind dest q := by
  have := a.high
  refine ⟨a.high,?_,?_⟩
  · rw [b.regs 4 (by decide) (by decide),b.regs q.port (by intro eq;rw [eq] at this;contradiction) (by intro eq;rw [eq] at this;contradiction)]
    exact a.path.move b.same
  simp only [← Finmap.mem_keys,b.keys]
  simpa only [Finmap.mem_keys] using a.target

theorem visit_exec (sp : Split s.heap h f) (zero : s.reg 0 = .nil) (a : Ready s h kind dest q) :
    ∃ t g, (visit q).exec s = some t ∧ Split t.heap g f ∧ Effect s t h g kind dest [q] := by
  let v := s.put 2 (s.reg q.port)
  let y := v.put 2 (dest q)
  have path : (follow q.path).exec v = some y := follow_exec sp zero rfl rfl a.path
  have stable : Stable s y := fun j _ ne => by simp [y,v,Store.put,ne]
  have at_ : y.reg 2 = dest q := rfl
  have test : y.reg 0 = .nil := zero
  rw [visit,Step.exec,Step.exec,Option.bind_some,Step.exec,path,Option.bind_some,Step.exec,at_,test]
  rcases a.target with nil|⟨i,mi,ptr,tag⟩
  · rw [ite_eq_left nil]
    refine ⟨y,h,rfl,sp,stable,rfl,fun _ _ => rfl,?_⟩
    intro j r lk;simp [nil,lk]
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp mi
  obtain ⟨t,g,exe,part,rd,same,regs,keys⟩ :=
    scrubFields_exec (s:=y) sp ptr lk (siteFields q.cut)
  rw [ite_eq_right (by simp [ptr])]
  rw [stable.ports] at rd
  refine ⟨t,g,exe,part,fun j l m => (regs j l).trans (stable j l m),keys,?_,?_⟩
  · intro j off
    exact same j (by rintro rfl;rw [tag] at off;contradiction)
  intro j u read
  by_cases e : j = i
  · subst j
    obtain rfl := Option.some.inj (read.symm.trans lk)
    simpa [ptr,edited,tag] using rd
  simp [ptr,e,same j e,read]

theorem Effect.cons (a : Effect s t h g kind dest [q]) (b : Effect t u g k kind dest qs) :
    Effect s u h k kind dest (q::qs) := by
  refine ⟨fun j m n => (b.regs j m n).trans (a.regs j m n),b.keys.trans a.keys,
    fun j n => (b.same j n).trans (a.same j n),?_⟩
  intro j r lk
  rw [b.read _ _ (a.read _ _ lk),a.regs.ports]
  by_cases e : Word.ptr j = dest q <;> by_cases m : Word.ptr j ∈ qs.map dest <;>
    simp [e,m,edited,cleaned_twice]

end Scrubbing

end DCH.Unified.Merger.DisjointCoreWindow
