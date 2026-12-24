module

public import DCH.Merger.Machine.ReplaceAllocatedScene
public import DCH.Merger.Machine.BridgeRayMaster

/-! Recover the four source-boundary fingers from the public master
directory and the detached pivot. The indexed finite queue can remain
in the caller's registers throughout all four variable-length walks. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RayScan Overlay
open scoped Classical
variable {was : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}

def SplicePost.rayEdit (post : SplicePost was t I d p L root l r A B es xs slots) : RayScan.Edit :=
  ⟨d,post.guards.old,post.guards.before,xs,post.guards.after_,cells (!d) A B⟩

theorem SplicePost.ray_before (post : SplicePost was t I d p L root l r A B es xs slots) :
    post.rayEdit.before=fun g => cells g A B := by
  funext g
  by_cases eq : g=d
  · subst g;exact (ite_eq_left (rfl : d=d)).trans post.guards.source.symm
  · have flip : (!d)=g := by cases d <;> cases g <;> simp_all
    exact (ite_eq_right eq).trans (congrArg (fun b => cells b A B) flip)

theorem SplicePost.ray_after (post : SplicePost was t I d p L root l r A B es xs slots) :
    post.rayEdit.after_=post.chain := by
  funext g
  by_cases eq : g=d
  · subst g;simp [SplicePost.rayEdit,RayScan.Edit.after_,SplicePost.chain,patched]
  · have flip : (!d)=g := by cases d <;> cases g <;> simp_all
    simp [SplicePost.rayEdit,RayScan.Edit.after_,SplicePost.chain,patched,eq,flip]

private theorem repaint_other {dir xs f} (unused : ∀i,f≠rayField i) (is : List Ray) (h : Storage) (live : dir∈h.keys) :
    read (repaint dir xs is h) dir f=read h dir f := by
  induction is generalizing h with
  | nil => rfl
  | cons i is ih =>
    rw [repaint,ih _ (by rwa [set_keys]),set_read live]
    simp [unused i]

def rayGuards (d : Bool) : Code := .seq (load 0 (SharedHandle.side d) 6) (.seq (load 6 8 3) (load 6 1 4))
def rayWalk (d : Bool) : Routine R F := .seq 5 ((rayGuards d).code 5) (repairDirectory d)
def recoverFingers (d : Bool) : Routine (R+R) F := .seq (low 5) ((reopen.code 5).bank R) (Caller.scopedCall (rayWalk d) 5)

def fingerBase := reopen.cost+2+Caller.allowance R F+(rayGuards false).cost
def fingerCharge (n : ℕ) := fingerBase+costList (fun i => fixCost i.1 i.2 n) allRays

theorem fingerCharge_linear (n : ℕ) :
    fingerCharge n≤(fingerCharge 0+4*(unit false+unit true))*(1+n) := by
  simp only [fingerCharge,allRays,costList,fixCost,Nat.mul_zero,Nat.add_zero]
  rw [Nat.mul_add,Nat.mul_one]
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem SplicePost.recover_fingers (post : SplicePost was t I d p L root l r A B es xs slots) {regs : Fin 10→Word}
    (old : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es) (legal : LegalReplace I d p L)
    (gp : GeneralPosition (I.replace d p L).points) (ex : exclusive (I.replace d p L))
    (s : Mem) (extra : Reg→Word) (sources : ∀g,Thread s.heap (headers l r g) (post.chain g))
    (points : ∀g,(post.chain g).map Cell.point=UpperChain ((I.replace d p L).side g).toFinset)
    (hdr : ∀g,s.reg (header g)=.ptr (headers l r g)) (dir : ℕ)
    (master : read s.heap l 2=some (.ptr root)) (attached : read s.heap root 0=some (.ptr dir))
    (cache : RayScan.Directory s.heap dir (fun g => cells g A B))
    (handle : s.reg 0=.ptr (post.loc p)) (shell : read s.heap (post.loc p) (SharedHandle.side d)=some (.ptr post.guards.old.addr))
    (pred : read s.heap post.guards.old.addr 8=some (word post.guards.before.getLast?))
    (succ : read s.heap post.guards.old.addr 1=some (word post.guards.after_.head?))
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃(u : Mem) (tmp : Reg→Word) (k : ℕ),(recoverFingers d).Runs (s.extend extra) (u.extend tmp) k s.size ∧
      k+rayPotential (I.replace d p L)≤rayPotential I+fingerCharge L.length ∧
      RayScan.Directory u.heap dir post.chain ∧ u.reg 38=.ptr dir ∧
      u.heap.keys=s.heap.keys ∧ (∀j f,j≠dir ∨ (∀i,f≠rayField i) → read u.heap j f=read s.heap j f) ∧
      ∀k : Reg,k≠38 → u.reg k=s.reg k := by
  let e := post.rayEdit
  have own : e.owner=d := rfl
  have pt : e.pivot.point=p := post.guards.point
  have valid : e.Valid I L := by
    refine ⟨fun g => post.ray_before ▸ (old.side_points g).trans (old.legal.side_canonical g),?_,?_,post.packetPoints⟩
    · rw [own,pt,post.ray_after];exact points
    · change ((post.guards.before++post.guards.old::post.guards.after_).map Cell.addr).Nodup
      rw [←post.guards.source]
      have nd := old.shells
      simp only [SharedHandle.Alignment.addresses,List.map_append,List.nodup_append] at nd
      cases d;exact nd.1;exact nd.2.1
  let m := s.put 38 (.ptr dir)
  let a := m.put 6 (.ptr post.guards.old.addr)
  let b := a.put 3 (word post.guards.before.getLast?)
  let c := b.put 4 (word post.guards.after_.head?)
  have opened := reopen_run s (hdr false) master attached
  have guard : (rayGuards d).exec m=some c := by
    have first : (load 0 (SharedHandle.side d) 6 : Code).exec m=some a := read_exec (by simpa [m,Store.put] using handle) shell
    have left : (load 6 8 3 : Code).exec a=some b := read_exec (by simp [a,Store.put]) pred
    have right : (load 6 1 4 : Code).exec b=some c := read_exec (by simp [b,a,Store.put]) succ
    simp [rayGuards,Script.exec,first,left,right]
  have ready : RayScan.Ready e (headers l r) dir c := by
    refine ⟨post.ray_after ▸ sources,?_,?_,?_,?_,?_,?_,?_⟩
    · intro g
      cases g
      · simpa [c,b,a,m,Store.put,BridgeCode.header] using hdr false
      · simpa [c,b,a,m,Store.put,BridgeCode.header] using hdr true
    all_goals first | exact nul | exact zero | rfl
  have legal' : LegalReplace I e.owner e.pivot.point L := by simpa only [own,pt] using legal
  have call := update_pass e valid legal' (own ▸ pt ▸ gp) (own ▸ pt ▸ ex) allRays (by decide) c (headers l r) dir ready
    (fun i _ => post.ray_before ▸ cache i)
  obtain ⟨z,k,walk,cost,heap,_,_⟩ := call
  let u : Mem := ⟨m.reg,z.heap⟩
  have first := Routine.seq_runs (5 : Reg) (Script.sound _ 5 guard).1 walk
  have full := Routine.seq_runs (low 5) ((reopen.code 5).bank_runs extra (Script.sound _ 5 opened).1)
    (Caller.scoped_run (rayWalk d) 5 extra first)
  have live := Retained.read_live (cache (false,false))
  have finalHeap : u.heap=repaint dir post.chain allRays s.heap := by rw [←post.ray_after];exact heap
  have member (i : Ray) : i∈allRays := by rcases i with ⟨g,v⟩;cases g <;> cases v <;> decide
  have sameCost : (rayGuards d).cost=(rayGuards false).cost := by cases d <;> rfl
  refine ⟨u,m.reg,_,full.mono le_rfl (by simp [m,c,b,a,Store.size,Store.put]),?_,
    ?_,rfl,finalHeap ▸ repaint_keys ..,?_,fun j ne => Function.update_of_ne ne ..⟩
  · rw [own,pt] at cost
    unfold fingerCharge fingerBase rayPotential
    rw [sameCost];omega
  · intro i;rw [finalHeap,repaint_slot _ _ _ _ live,ite_eq_left (member i)]
  · intro j f no;rw [finalHeap]
    rcases no with ne|fields
    · simp only [FingerTree.Code.read,repaint_frame dir _ _ _ j ne]
    · by_cases eq : j=dir
      · subst j;exact repaint_other fields _ _ live
      · simp only [FingerTree.Code.read,repaint_frame dir _ _ _ j eq]

end DCH.Merger.Physical.PaperReplace
