module
public import DCH.Unified.Merger.DisjointCoreCreate.FindChoose
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge Archive
namespace Find

def visit : Bands.Code := .seq (Bands.pin 8) search (RegisterMap.program choose slots)

def head (s : Bank) (d : Bool) := s.reg (slots (lane d))
def kept (s t : Bank) (d : Bool) :=
  ∀ i : Fin 51, i.val < 11 → i ≠ lane d → t.reg (slots i) = s.reg (slots i)

variable {s : Bank} {x : Data} {p q : Loc} {f : Heap} {ss : List SiteData} {n : ℕ}

theorem find_runs (ls : ∀ b, Lane x s.heap b) (inc : x.hull ⊆ x.all) (trace : Plan x p q n)
    (left : (small s).reg 14 = .ptr p.addr) (right : (small s).reg 10 = .ptr q.addr)
    (chain : ChainAt f s.heap (head s p.side) ss) :
    ∃ t, visit.Runs s t (rate*(n+2)+154) (s.size+6) ∧
      Pushed x p q f s.heap t.heap (head t p.side) ss ∧ kept s t p.side := by
  obtain ⟨w,a,u,v,b,go,h,pt,hit,keep⟩ := search_runs ls inc trace left right
  let y := RegisterMap.gather slots w
  have low (i : Fin 51) (hi : i.val < 19) : y.reg i = s.reg (slots i) :=
    keep ⟨i.val,hi⟩
  have read_ : ∀ d, Lane x y.heap d := by change ∀ d, Lane x w.heap d;rw [h];exact ls
  have old : ChainAt f y.heap (y.reg (lane p.side)) ss := by
    rw [low _ (by cases p.side <;> decide),show y.heap = s.heap from h];exact chain
  obtain ⟨z,run,out,save⟩ := choose_runs read_ inc pt old ((low 14 (by decide)).trans left)
    ((low 10 (by decide)).trans right) hit.one hit.two hit.three hit.four
  have call := RegisterMap.runs _ slots w.reg run
  unfold y at call;rw [RegisterMap.store_gather] at call
  let t := RegisterMap.store slots w.reg z
  have get (i) : t.reg (slots i) = z.reg i := RegisterMap.inside slots w.reg z.reg i
  have sz : (RegisterMap.gather slots w).size = s.size := by change w.size = s.size;rw [Store.size,h];rfl
  refine ⟨t,(Routine.seq_runs _ go call).mono (by omega) (by omega),?_,?_⟩
  · rw [head,get,← show y.heap = s.heap from h];exact out
  intro i lim ne
  exact (get i).trans ((save i lim ne).trans (low i (by omega)))

theorem kept.right {t : Bank} {d} (k : kept s t d) :
    (small t).reg 10 = (small s).reg 10 := k 10 (by decide) (by cases d <;> decide)

theorem kept.other {t : Bank} {d} (k : kept s t d) : head t (!d) = head s (!d) :=
  k (lane (!d)) (by cases d <;> decide) (by cases d <;> decide)

theorem kept.port {t : Bank} {d} (k : kept s t d) (i : Bands.Port)
    (hi : i.val < 9) (a : i ≠ 4) (b : i ≠ 5) : Bands.slot t i = Bands.slot s i := by
  apply k ⟨i.val,by omega⟩ (by change i.val < 11;omega)
  intro e
  have z := congrArg Fin.val e
  cases d
  · exact a (Fin.ext z)
  exact b (Fin.ext z)

end Find
end DCH.Unified.Merger.DisjointCoreCreate
