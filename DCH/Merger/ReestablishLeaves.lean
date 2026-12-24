module

public import DCH.Merger.ReestablishJoined
public import DCH.Merger.ReestablishGapState
import Mathlib.Tactic

/-! A joined refinement retains the actual suspended splitter at every
resulting gap, including a joined splitter that suspends on its first
query. A subsequent call can reuse its exact geometric color history. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter
variable {S T : Finset Point} {G : Finset Shortcut}
local notation "C" => PointCertificate S T G

/-- Keep the complete local adjacency list and its actual closed handles
in the order induced by the sequence of inclusive splits. -/
inductive GapArchive (read : ℝ→SiteInput S) : C→C→List C→Type
  | stop (q : C) : GapArchive read q q []
  | cons (state : GapState read p w) (tail : GapArchive read w q rest) : GapArchive read p q (w::rest)

def GapArchive.append {read : ℝ→SiteInput S} {p q r : C} {a b : List C} :
    GapArchive read p q a → GapArchive read q r b → GapArchive read p r (a++b)
  | .stop _,rest => rest
  | .cons gap tail,rest => .cons gap (tail.append rest)

theorem Refines.archive {read : ℝ→SiteInput S} {p q : C} {xs : List ℝ} {s : Closed ℝ xs} {added calls}
    (run : Refines read p q xs s added calls) (rows : SiteRows read p.origin q.origin xs) :
    Nonempty (GapArchive read p q (added++[q])) := by
  induction run with
  | @suspend p q xs s later colors bits ord hm called gap =>
    have post := (s.query ord colors hm).property
    rw [called] at post
    obtain ⟨same,covered⟩ := post
    exact ⟨.cons ⟨xs,later,rows,same ▸ bits,same ▸ covered,gap⟩ (.stop _)⟩
  | @select p q xs s colors bits ord hm l r x v called origin key sepL sepR a b m n first second ihL ihR =>
    have post := (s.query ord colors hm).property
    rw [called] at post
    obtain ⟨i,found,hl,hr,tip,_⟩ := post
    obtain ⟨pos,bound⟩ := found.real
    cases i with
    | zero => omega
    | succ j =>
      have live : j<xs.length := by omega
      have point : xs[j]=x := by
        rw [hl,List.take_succ_eq_append_getElem live,List.getLast?_append] at tip
        simpa using tip
      obtain ⟨near,far⟩ := rows.split live
      obtain ⟨L⟩ := ihL (by simpa only [hl,origin,point] using near)
      obtain ⟨R⟩ := ihR (by simpa only [hr,Nat.succ_sub_one,origin,point] using far)
      exact ⟨by simpa [List.append_assoc] using L.append R⟩

end DCH.Merger
