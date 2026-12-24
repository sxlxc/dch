module
public import DCH.Unified.Merger.Splitter.ClosedBoundary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

open Junction

def ranks : Tape ℕ := ⟨Nat.succ,Nat.pred⟩
theorem rankMap (n : ℕ) : ranks.Maps n id := fun _ _ => ⟨rfl,rfl⟩

def result : Option ℕ → Action
  | none => .suspend
  | some i => .found i

theorem rankCompare (c : ProtectedColoring n) (i : ℕ) :
    testPair c.inspect (i,ranks.next i) = interpret id (probe c.inspect i) :=
  probe_eq (f:=⟨c.inspect,fun _ => rfl⟩) (fun _ => rfl) i

def stageLoop (oracle : Program) := loop (seq transferCode (boundaryCode oracle))
def stageScan (oracle : Program) := seq (boundaryCode oracle) (stageLoop oracle)
def stagePeak (b f : Rows) (xs ys : List Item) := (b ∪ f).keys.card+2*(xs.length+ys.length)+1
def perMove (cost : ℕ) := extendCost+2*cost+64

variable {s t right : Mem} {orig xs ys zs : List Item} {h g b f : Rows} {p q : ℕ}
  {c : ProtectedColoring orig.length} {oracle : Program} {cost : ℕ}

theorem StageRep.keep (a : StageRep s right xs ys zs p q h g b f) (k : Preserved s t) :
    StageRep t right xs ys zs p q h g b f :=
  ⟨k.rep a.left,a.rightTree,a.packet,(k.reg 31 (by decide)).trans a.cursor,
    (k.reg 30 (by decide)).trans a.last⟩

theorem StageRep.size (a : StageRep s right xs ys zs p q h g b f) :
    s.size ≤ stagePeak b f xs ys := by
  have sz := a.left.size_le
  rw [a.packet.card] at sz
  unfold stagePeak;omega

theorem stage_parts {i m : ℕ} {out : Option ℕ}
    (stage : Dynamic.Stage ranks c.inspect i out m)
    (a : StageRep s right xs ys zs p q h g b f)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) orig c)
    (eq : values (xs ++ ys ++ zs) = values orig) (first : i = xs.length) (bound : m ≤ ys.length)
    (ord : ((xs ++ ys).map Item.key).Pairwise (· < ·)) :
    ∃ u t ls p' h' g' w, Run (boundaryCode oracle) s u (2*cost+36) s.size ∧
      u.size = s.size ∧ Run (stageLoop oracle) u t w (stagePeak b f xs ys) ∧
      StageRep t right ls (ys.drop m) zs p' q h' g' b f ∧
      Seen t (ptr (ls ++ ys.drop m ++ zs)) ls.length (result out) ∧
      values ls = values (xs ++ ys.take m) ∧
      2*cost+36+1+w+C_pot_ins*p' ≤ C_pot_ins*p+perMove cost*(m+1) := by
  induction stage generalizing s xs ys p h g with
  | @stop i seen | @split i _ seen =>
    subst i
    obtain ⟨u,go,k,z⟩ := boundary_runs a color eq
    rw [rankCompare] at seen
    cases e : probe c.inspect xs.length <;> rw [e] at seen <;> simp [interpret] at seen
    all_goals
      try subst_vars
      rw [e] at z
      have au := a.keep k
      have stop : u.reg 29 = u.reg 27 := z.dir.trans au.left.null.symm
      refine ⟨u,u,xs,p,h,g,1,go,k.fixed.size,(doneLoop stop).mono le_rfl au.size,au,
        z,by simp,?_⟩
      simp [perMove];omega
  | @next i out m seen tail ih =>
    subst i
    obtain ⟨u,go,k,z⟩ := boundary_runs a color eq
    rw [rankCompare] at seen
    have e : probe c.inspect xs.length = .right := by
      cases e : probe c.inspect xs.length <;> rw [e] at seen <;> simp [interpret] at seen ⊢
    rw [e] at z
    have au := a.keep k
    have ne : u.reg 29 ≠ u.reg 27 := by simp [z.dir,tag,au.left.null]
    cases ys with
    | nil => simp at bound
    | cons j ys =>
      have lt : ∀ x ∈ xs, x.key < j.key := by
        rw [List.map_append,List.pairwise_append] at ord
        exact fun x hx => ord.2.2 _ (List.mem_map_of_mem hx) _ (by simp)
      obtain ⟨v,addr,r,hv,gv,w,step,rep,pkt,cur,stable,red,blue,fee⟩ :=
        transfer_runs au.left au.packet au.cursor lt
      have av : StageRep v right (xs ++ [⟨addr,j.key,j.payload⟩]) ys zs r q hv gv b f :=
        ⟨rep,a.rightTree,pkt,cur,stable.trans au.last⟩
      have co : Oracle oracle cost f (v.reg 4) (v.reg 5) orig c := by
        rw [red,blue,k.reg 4 (by decide),k.reg 5 (by decide)];exact color
      obtain ⟨u',t,ls,p',h',g',w',pr,sz,more,at_,ans,vals,paid⟩ :=
        ih av co (by simpa [values] using eq) (by simp [ranks]) (by simpa using bound)
          (by simpa using ord)
      have vs := av.size
      have us := au.size
      refine ⟨u,t,ls,p',h',g',_,go,k.fixed.size,(moreLoop ne (step.seq pr) more).mono le_rfl ?_,
        at_,ans,by simpa [values] using vals,?_⟩
      · unfold stagePeak at *
        simp only [List.length_cons,List.length_append,List.length_nil] at *
        omega
      · rw [Nat.mul_succ (perMove cost) (m+1)]
        unfold perMove at *
        omega

theorem stage_scan_runs (a : StageRep s right xs ys zs p q h g b f)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) orig c)
    (eq : values (xs ++ ys ++ zs) = values orig)
    (valid : SplitterJoin.Valid c xs.length (xs.length+ys.length))
    (ord : ((xs ++ ys).map Item.key).Pairwise (· < ·)) :
    let ans := SplitterJoin.query c xs.length (xs.length+ys.length) valid
    ∃ t ls p' h' g' w, Run (stageScan oracle) s t w (stagePeak b f xs ys) ∧
      StageRep t right ls (ys.drop ans.transfers) zs p' q h' g' b f ∧
      Seen t (ptr (ls ++ ys.drop ans.transfers ++ zs)) ls.length (result (Dynamic.found id ans.outcome)) ∧
      values ls = values (xs ++ ys.take ans.transfers) ∧
      w+C_pot_ins*p' ≤ C_pot_ins*p+perMove cost*(ans.transfers+1) := by
  have st := Dynamic.stage (rankMap orig.length) (test:=c.inspect) (fun _ _ => rfl) valid
  obtain ⟨pos,hi,_⟩ := SplitterJoin.query_correct valid
  obtain ⟨u,t,ls,p',h',g',w,go,_,more,rest⟩ := stage_parts st a color eq rfl (by omega) ord
  exact ⟨t,ls,p',h',g',_,(go.seq more).mono le_rfl (max_le a.size le_rfl),rest⟩

end DCH.Unified.Merger.Splitter.ClosedTree
