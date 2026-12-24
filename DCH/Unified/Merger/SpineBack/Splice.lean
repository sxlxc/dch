module
public import DCH.Unified.Merger.SpineBack.Paths
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open ArchivePath Extract
open DisjointCoreBack (poke poke_runs Live)

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}

variable {l m t : List ℕ} {j : Fin 10}

def dirArgs (l m t : List ℕ) : Fin 16 → Word :=
  ![optPtr m.getLast?,front t,optPtr l.getLast?,front (m ++ t),.nil,.nil,.nil,.nil,
    .nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def dirCode (j : Fin 10) : Code := .seq 8 (poke 0 j 1) (poke 2 j 3)
def spliceCode := Banks.join (dirCode 8) (dirCode 7) 8
def spliceArgs (l m t : List ℕ) :=
  (Banks.store (dirArgs l m t) (dirArgs t.reverse m.reverse l.reverse) ∅).reg

theorem dirRuns (mask : Mask g h (schedule x)) (sp : Split k h f)
    (port : j = 7 ∨ j = 8)
    (all : ∀ i ∈ l ++ (m ++ t), Site g (schedule x) (some i)) :
    (dirCode j).Runs ⟨dirArgs l m t,k⟩ ⟨dirArgs l m t,spliceDir k j l m t⟩ 5 k.keys.card ∧
    Split (spliceDir k j l m t) (spliceDir h j l m t) f ∧
    Mask g (spliceDir h j l m t) (schedule x) := by
  have site {o : Option ℕ} (sub : ∀ i, o = some i → i ∈ l ++ (m ++ t)) :
      Site g (schedule x) o := fun i e => all i (sub i e) i rfl
  have a := site (o:=m.getLast?) fun _ e => List.mem_append_right _
    (List.mem_append_left _ (List.mem_of_getLast? e))
  have b := site (o:=l.getLast?) fun _ e => List.mem_append_left _ (List.mem_of_getLast? e)
  have c := site (o:=t.head?) fun _ e => List.mem_append_right _
    (List.mem_append_right _ (List.mem_of_head? e))
  have d := site (o:=(m++t).head?) fun _ e => List.mem_append_right _ (List.mem_of_head? e)
  have allow {o} (s : Site g (schedule x) o) (i) (e : o = some i) :
      Allowed g (schedule x) i j := by rcases port with rfl|rfl;exact (s i e).1;exact (s i e).2
  have one := install mask (allow a) c.valid
  have two := install one (allow b) d.valid
  have part := separate sp mask a.valid j (front t)
  let z := updField k m.getLast? j (front t)
  have run := poke_runs (s:=⟨dirArgs l m t,k⟩) (src:=0) (dst:=1) (w:=front t) j rfl rfl rfl
    (active (s:=⟨dirArgs l m t,k⟩) mask sp a.valid)
  have next_ := poke_runs (s:=⟨dirArgs l m t,z⟩) (src:=2) (dst:=3) (w:=front (m++t)) j rfl rfl rfl
    (active (s:=⟨dirArgs l m t,z⟩) one part b.valid)
  exact ⟨(Routine.seq_runs 8 run next_).mono le_rfl (max_le le_rfl run.output_size),
    separate part one b.valid _ _,two⟩

theorem spliceOff {i : ℕ} (ne : i ∉ l ++ (m ++ t)) :
    (splice h l m t).lookup i = h.lookup i := by
  simp only [List.mem_append,not_or] at ne
  have last {xs : List ℕ} (n : i ∉ xs) : xs.getLast? ≠ some i := fun e => n (List.mem_of_getLast? e)
  rw [splice,spliceDir,updField_lookup_ne _ _ (last (mt List.mem_reverse.mp ne.2.2)),
    updField_lookup_ne _ _ (last (mt List.mem_reverse.mp ne.2.1)),spliceDir,
    updField_lookup_ne _ _ (last ne.1),updField_lookup_ne _ _ (last ne.2.1)]

theorem spliceRuns (mask : Mask g h (schedule x)) (sp : Split k h f)
    (all : ∀ i ∈ l ++ (m ++ t), Site g (schedule x) (some i)) :
    ∃ y, spliceCode.Runs ⟨spliceArgs l m t,k⟩ y 11 k.keys.card ∧
      Split y.heap (splice h l m t) f ∧ Mask g (splice h l m t) (schedule x) := by
  obtain ⟨go,a,b⟩ := dirRuns mask sp (.inr rfl) all
  obtain ⟨run,out,res⟩ := dirRuns (l:=t.reverse) (m:=m.reverse) (t:=l.reverse) b a (.inl rfl)
    (by intro i n;apply all;simp only [List.mem_append,List.mem_reverse] at n ⊢;tauto)
  exact ⟨_,(Banks.runs 8 go run).mono le_rfl (max_le le_rfl go.output_size),out,res⟩

end DCH.Unified.Merger.SpineBack
