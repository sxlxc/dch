module
public import DCH.Unified.Merger.DisjointCoreCreate.CellFacts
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

open Archive SymbolicCreate
open TieBookWrapper (Split leftRead rightRead)
namespace Log

variable {x : Data} {I : Inputs} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {w : Word} {n : Option ℕ} {o : OwnerRec}

def prior (w : Word) (xs : List ℕ) (i : ℕ) := if i = 0 then w else prev xs i

theorem row (st : Archive.Stack h w ss) (i : ℕ) (hi : i < ss.length) :
    let ids := ss.map SiteData.addr
    h.lookup ss[i].addr = some (siteRow ss[i] (prior w ids i) (next ids i)) := by
  induction st generalizing i with
  | nil => contradiction
  | @cons g k p v vs block tail fr sep ih =>
    apply rightRead sep
    cases i with
    | zero =>
      have eq (xs : List ℕ) : xs[0]? = xs.head? := by cases xs <;> rfl
      simp [prior,next,eq,top,firstId]
    | succ i =>
      have lim : i < vs.length := by simpa using hi
      have lk := ih i lim
      have ne : vs[i].addr ≠ v.addr := fun e => fr (e ▸ Finmap.mem_of_lookup_eq_some lk)
      have eq : prior p (v.addr::vs.map SiteData.addr) (i+1) =
          prior (.ptr v.addr) (vs.map SiteData.addr) i := by
        cases i with
        | zero => rfl
        | succ i =>
          cases vs with
          | nil => contradiction
          | cons z zs => simp [prior,prev]
      simp only [List.getElem_cons_succ,List.map_cons,eq,Finmap.lookup_insert_of_ne _ ne]
      exact lk

theorem headers (st : Archive.Stack g .nil ss) (sub : HeapSub g h) (i : ℕ) (hi : i < ss.length) :
    let ids := ss.map SiteData.addr
    h.lookup ss[i].addr = some (siteRow ss[i] (prev ids i) (next ids i)) := by
  have eq : prior .nil (ss.map SiteData.addr) i = prev (ss.map SiteData.addr) i := by
    cases i <;> rfl
  have lk := row st i hi
  dsimp only at lk;rw [eq] at lk
  exact sub _ _ lk

theorem resident (st : Archive.Stack g .nil (x.archive b)) (sub : HeapSub g h)
    (ok : ∀ v ∈ x.archive b, Facts x b h v) (inc : x.hull ⊆ x.all) :
    Resident x h b := by
  constructor
  · intro i hi
    have a := ok _ (List.getElem_mem hi)
    refine ⟨headers st sub i hi,a.low,a.high,a.closed,?_⟩
    intro o m
    have c := a.owner o m
    exact ⟨c.1,c.2.members inc⟩
  · intro s m
    obtain ⟨r,e⟩ := (ok _ m).keys
    rw [e];exact Payload.keyOrder _ _
  intro s m
  have a := ok _ m
  obtain ⟨_,e⟩ := a.keys
  exact ⟨a.sub,by rw [e,List.length_map],⟨_,a.tree.closed⟩,a.storage,a.tree.flag⟩

end Log
end DCH.Unified.Merger.DisjointCoreCreate
