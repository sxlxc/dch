module
public import DCH.Unified.Merger.DisjointCoreWindow.SpliceOutput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

namespace ArchivePath

def maskPort : List Port → Step 124 10
  | [] => .skip
  | k :: ks => .ifEq 1 k (.clear 1) (maskPort ks)

def scrubField (j : Fin 10) : Step 124 10 :=
  .seq (.read 2 j 1) (.seq (maskPort sitePorts) (.write 2 j 1))

def scrubFields : List (Fin 10) → Step 124 10
  | [] => .skip
  | j :: js => .seq (scrubField j) (scrubFields js)

def clean (ws : List Word) (w : Word) : Word := if w ∈ ws then .nil else w

def cleaned (ws : List Word) (js : List (Fin 10)) (r : Row) : Row :=
  fun k => if k ∈ js then clean ws (r k) else r k

theorem mask_exec (s : State) (ks : List Port) :
    (maskPort ks).exec s = some (s.put 1 (clean (ks.map s.reg) (s.reg 1))) := by
  induction ks with
  | nil => simp [maskPort,Step.exec,clean,Store.put]
  | cons i is ih =>
    rw [maskPort,Step.exec,ih]
    by_cases e : s.reg 1 = s.reg i <;> simp [Step.exec,clean,e]

variable {s : State} {h f : Heap} {i : ℕ} {r : Row}

theorem scrub_exec (sp : Split s.heap h f) (cur : s.reg 2 = .ptr i)
    (read : h.lookup i = some r) (j : Fin 10) :
    ∃ t, (scrubField j).exec s = some t ∧
      Split t.heap (h.insert i (Function.update r j (clean (sitePorts.map s.reg) (r j)))) f ∧
      ∀ k, k ≠ 1 → t.reg k = s.reg k := by
  let y := s.put 1 (r j)
  let w := clean (sitePorts.map s.reg) (r j)
  let z := y.put 1 w
  have regs (k : Port) (m : k ≠ 1) : z.reg k = s.reg k := by simp [z,y,Store.put,m]
  have same : sitePorts.map y.reg = sitePorts.map s.reg := by
    apply List.map_congr_left
    intro k mk
    have ge := ports_safe k mk
    exact Function.update_of_ne (by omega) ..
  have test : (maskPort sitePorts).exec y = some z := by
    rw [mask_exec,same,show y.reg 1 = r j by simp [y,Store.put]]
  have load : (Step.read 2 j 1).exec s = some y := by simp [Step.exec,cur,sp.read read,y]
  refine ⟨{z with heap := s.heap.insert i (Function.update r j w)},?_,
    sp.insert (sp.sep _ (Finmap.mem_of_lookup_eq_some read)) _,regs⟩
  rw [scrubField,Step.exec,load,Option.bind_some,Step.exec,test,Option.bind_some]
  simp [Step.exec,regs 2 (by decide),cur,show z.heap = s.heap by rfl,sp.read read,
    show z.reg 1 = w by simp [z,Store.put]]

theorem cleaned_cons (ws : List Word) (j : Fin 10) (js : List (Fin 10)) (r : Row) :
    cleaned ws js (Function.update r j (clean ws (r j))) = cleaned ws (j::js) r := by
  funext k
  by_cases eq : k = j
  · subst k
    by_cases m : r j ∈ ws <;> simp [cleaned,clean,m]
  simp [cleaned,eq]

end ArchivePath

end DCH.Unified.Merger.DisjointCoreWindow
