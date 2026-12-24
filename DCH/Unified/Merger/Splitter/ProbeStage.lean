module
public import DCH.Unified.Merger.Splitter.ProbePair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical
open OracleArray.ProbeTree OracleArray.ProbeTree.Junction

/-- The right tree is framed. Register 30 holds its first item or a sentinel. -/
def dynamicStageRoutine (colorRoutine : Code) : Code :=
  Routine.seq 27 (probeStepRoutine colorRoutine)
    (Routine.repeatWhile (.equal 29 20) 27
      (Routine.seq 27 transferCell (probeStepRoutine colorRoutine)))

def Boundary (xs : List Item) := (xs.getLast?.map Item.payload).getD Word.nil

def Aligned (t : Tape Word) (right : Word) : Word → List Item → Prop
  | x, [] => t.next x = right
  | x, y::ys => t.next x = y.payload ∧ Aligned t right y.payload ys

def StageAnswer (s : Mem) : Option Word → Prop
  | none => s.reg 21 = .nil ∧ s.reg 29 = .nil
  | some v => Points s.heap (s.reg 21) v ∧ s.reg 29 = .nil

theorem Packet.liftPoints {xs : List Item} {f g : Rows} {w y : Word}
    (packet : Packet f xs g) (point : Points f w y) : Points g w y := by
  induction packet with
  | nil => exact point
  | @cons i _ _ _ _ fresh _ _ _ _ ih =>
    cases w with
    | nil | scalar => exact point
    | ptr a =>
      obtain ⟨r,k,v⟩ := ih
      have ne : a ≠ i.addr := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some k)
      exact ⟨r,by rw [Finmap.lookup_insert_of_ne _ ne];exact k,v⟩

theorem boundaryPoints {s : Mem} {xs : List Item} {p h g} (a : OpenTreeRep s xs p h g) :
    Points s.heap (s.reg 25) (Boundary xs) := by
  rw [a.right,lastPtr,Boundary]
  cases e : xs.getLast? with
  | none => rfl
  | some i =>
    obtain ⟨r,k,_,v⟩ := a.lookup (List.mem_of_mem_getLast? e)
    exact ⟨r,k,v⟩

theorem otherPoints {s : Mem} {xs ys : List Item} {p h g f} {t : Tape Word} {x y : Word}
    (a : OpenTreeRep s xs p h g) (packet : Packet f ys g)
    (cursor : s.reg 31 = firstPtr ys) (last : Points f (s.reg 30) y)
    (ok : Aligned t y x ys) : Points s.heap (other s) (t.next x) := by
  rw [a.heap,other,cursor]
  cases packet with
  | nil =>
    rw [show t.next x = y from ok]
    change Points (h ∪ g) (s.reg 30) y
    cases e : s.reg 30 with
    | nil | scalar => rw [e] at last; exact last
    | ptr b =>
      rw [e] at last
      obtain ⟨r,k,v⟩ := last
      have away : b ∉ h := fun m => a.disj b m (Finmap.mem_of_lookup_eq_some k)
      exact ⟨r,by rw [Finmap.lookup_union_right away];exact k,v⟩
  | @cons i _ _ r _ _ _ pay _ =>
    have away : i.addr ∉ h := fun m => a.disj _ m (Finmap.mem_insert.mpr (.inl rfl))
    rw [ok.1]
    simp only [firstPtr,List.head?_cons,Option.map_some,optPtr,reduceCtorEq,ite_false]
    exact ⟨r,by rw [Finmap.lookup_union_right away,Finmap.lookup_insert],pay⟩

def stageCharge (cost : ℕ) := extendCost + 2*cost + 36

private theorem stageParts {s : Mem} {xs ys : List Item} {p h g f} {t : Tape Word}
    {x y : Word} {out : Option Word} {m : ℕ} {test : Word → Bool × Bool}
    {colorRoutine : Code} {cost : ℕ} (color : ColorSpec colorRoutine test cost)
    (stage : Dynamic.Stage t test x out m) (a : OpenTreeRep s xs p h g) (packet : Packet f ys g)
    (cursor : s.reg 31 = firstPtr ys) (last : Points f (s.reg 30) y)
    (first : Boundary xs = x) (ok : Aligned t y x ys) (bound : m ≤ ys.length)
    (ord : ((xs ++ ys).map Item.key).Pairwise (· < ·)) :
    ∃ mid u zs q h' g' w,
      (probeStepRoutine colorRoutine).Runs s mid (2*cost+20) s.size ∧ mid.size = s.size ∧
      (Routine.repeatWhile (.equal 29 20) 27 (Routine.seq 27 transferCell (probeStepRoutine colorRoutine))).Runs mid u w (f.keys.card+2*(xs.length+ys.length)+1) ∧
      OpenTreeRep u zs q h' g' ∧ Packet f (ys.drop m) g' ∧ u.reg 31 = firstPtr (ys.drop m) ∧
      u.reg 30 = s.reg 30 ∧ StageAnswer u out ∧ values zs = values (xs ++ ys.take m) ∧
      2*cost+20+1+w + C_pot_ins*q ≤ C_pot_ins*p + stageCharge cost*(m+1) := by
  induction stage generalizing s xs ys p h g with
  | @stop x seen | @split x _ seen =>
    obtain ⟨u,pr,same,tag,res⟩ := probeStepRoutine_runs color
      (first ▸ boundaryPoints a : Points s.heap (s.reg 25) x) (otherPoints a packet cursor last ok) a.null
    rw [seen] at res
    have stop : (Comparison.equal 29 20).target u = some false := by
      simp [Comparison.target,tag,res.1]
    have sz := a.size_le
    rw [packet.card] at sz
    have us : u.size = s.size := by rw [Store.size,same.1];rfl
    refine ⟨u,u,xs,p,h,g,1,pr,us,?_,same.rep a,packet,
      (same.2 31 (by decide)).trans cursor,same.2 30 (by decide),⟨res.2,res.1⟩,
      by simp,by simp [stageCharge];omega⟩
    exact (Routine.while_done stop).mono le_rfl (by omega)
  | @next x out m seen tail ih =>
    obtain ⟨u,pr,same,tag,res⟩ := probeStepRoutine_runs color
      (first ▸ boundaryPoints a : Points s.heap (s.reg 25) x) (otherPoints a packet cursor last ok) a.null
    rw [seen] at res
    have go : (Comparison.equal 29 20).target u = some true := by
      simp [Comparison.target,tag,show u.reg 29 = .scalar 1 from res]
    cases ys with
    | nil => simp at bound
    | cons i ys =>
      have lt : ∀ j ∈ xs, j.key < i.key := by
        rw [List.map_append,List.pairwise_append] at ord
        exact fun j hj => ord.2.2 _ (List.mem_map_of_mem hj) _ (by simp)
      obtain ⟨v,b,q,h',g',w,cell,rep,packet',cur,stable,fee⟩ :=
        transferCell_runs (i:=i) (same.rep a) packet ((same.2 31 (by decide)).trans cursor) lt
      have keep := stable.trans (same.2 30 (by decide))
      have last' : Points f (v.reg 30) y := by rw [keep]; exact last
      obtain ⟨mid,z,zs,r,h'',g'',k,one,ms,two,rep',pack,cc,kk,ans,eq,paid⟩ :=
        ih rep packet' cur last' (by simp [Boundary,ok.1]) (by rw [ok.1];exact ok.2)
          (by simpa using bound) (by simpa using ord)
      have sz := a.size_le
      have us : u.size = s.size := by rw [Store.size,same.1];rfl
      have vs := rep.size_le
      rw [packet.card] at sz
      rw [packet'.card] at vs
      refine ⟨u,z,zs,r,h'',g'',w+1+(2*cost+20)+2+k,pr,us,?_,rep',pack,cc,kk.trans keep,ans,
        by simpa [values] using eq,?_⟩
      · refine (Routine.while_step go (Routine.seq_runs 27 cell one) two).mono le_rfl ?_
        simp only [List.length_cons,List.length_append,List.length_nil] at sz vs ⊢
        omega
      · rw [Nat.mul_succ (stageCharge cost) (m+1)]
        unfold stageCharge at *
        omega

theorem dynamicStageRoutine_runs {s : Mem} {xs ys : List Item} {p h g f} {t : Tape Word}
    {x y : Word} {out : Option Word} {m : ℕ} {test : Word → Bool × Bool}
    {colorRoutine : Code} {cost : ℕ} (color : ColorSpec colorRoutine test cost)
    (stage : Dynamic.Stage t test x out m) (a : OpenTreeRep s xs p h g) (packet : Packet f ys g)
    (cursor : s.reg 31 = firstPtr ys) (last : Points f (s.reg 30) y)
    (first : Boundary xs = x) (ok : Aligned t y x ys) (bound : m ≤ ys.length)
    (ord : ((xs ++ ys).map Item.key).Pairwise (· < ·)) :
    ∃ u zs q h' g' w,
      (dynamicStageRoutine colorRoutine).Runs s u w (f.keys.card+2*(xs.length+ys.length)+1) ∧
      OpenTreeRep u zs q h' g' ∧ Packet f (ys.drop m) g' ∧ u.reg 31 = firstPtr (ys.drop m) ∧
      u.reg 30 = s.reg 30 ∧ StageAnswer u out ∧ values zs = values (xs ++ ys.take m) ∧
      w + C_pot_ins*q ≤ C_pot_ins*p + stageCharge cost*(m+1) := by
  obtain ⟨mid,u,zs,q,h',g',w,pr,_,loop,rest⟩ :=
    stageParts color stage a packet cursor last first ok bound ord
  have sz := a.size_le
  rw [packet.card] at sz
  exact ⟨u,zs,q,h',g',_,(Routine.seq_runs 27 pr loop).mono le_rfl (by omega),rest⟩

end DCH.Unified.Merger.Splitter
