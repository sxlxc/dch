module

public import DCH.Merger.Machine.LostEqualityFacing
public import DCH.Merger.Machine.GuardPair
public import DCH.Merger.Machine.PacketRepair
public import DCH.Merger.Machine.PaperSpliceCall

/-! Select a working guard from the actual lost-equality register left
by Remove. A null slot starts the bounded outward walk in the clipped
thread. The other branch already holds the old equality address. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.WorkingGuard
open PointerMachine FingerTree.Code FingerTree.Code.Flow BridgeCode Historical Set Overlay GuardIndex
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "Prior" => discretize V G

def lost (d : Bool) : Reg := if d then 51 else 50
def firstRow (d : Bool) : Reg := if d then 57 else 56
def answer (d : Bool) : Reg := if d then 61 else 60

def Slot (d : Bool) {a b : End} (archive : Sites table a b) (loc : End→ℕ) (x : ℝ) (w : Word) : Prop :=
  (x∈forwardZone S V G → w=.nil) ∧ ∀ e, x∉forwardZone S V G →
    Nearest (!d) archive.certs archive.equalities (.equality e) x → w=.ptr (loc (.equality e))

theorem slot_after_sweep {row : EdgeEquality S V G→EqualityIndex.EndRow} (cols : ∀ e,(row e).column=e.point.1)
    (faces : ∀ e,LostEquality.Facing e (row e).pair) {a b : End} {ss : Sites table a b} {xs}
    (img : EqualityIndex.SiteImage row ss xs) (h : Storage) (room : Point→ℕ) (side d : Bool) {p z : Point}
    (edge : if d then Adjacent (upperVertices V) p z else Adjacent (upperVertices V) z p)
    (range : z.1∈Icc a.point.1 b.point.1) (inner : InnerSpan (UpperChain Prior) p.1)
    (above : roof (UpperChain S) p.1<roof (UpperChain Prior) p.1)
    (apart : ∀ x∈LostEquality.rows (fun e => (row e).pair) ss,room x.pivot=room p → x.pivot=p)
    (live : room p∈h.keys) (blank : read h (room p) (EqualityIndex.field side d)=some .nil)
    (loc : End→ℕ) (eqs : ∀ e,loc (.equality e)=(row e).addr) (w : Word)
    (stored : read (EqualityIndex.patch room side false xs h) (room p) (EqualityIndex.field side d)=some w) :
    Slot d ss loc z.1 w := by
  have spec := EqualityIndex.index_reads cols faces img h room side d edge range inner above apart live blank
  exact ⟨fun outside => Option.some.inj (stored.symm.trans (spec.1 outside)),
    fun e inside_ near => eqs e ▸ Option.some.inj (stored.symm.trans (spec.2 e (lt_of_not_ge inside_) near))⟩

def enter (d : Bool) : Code := assignments [.copy 2 58,.copy 3 59,.copy (firstRow d) 0]
def leave (d : Bool) : Code := assignments [.copy 0 (answer d),.copy 58 2,.copy 59 3]
def seek (d : Bool) : Routine 10 9 :=
  ⟨_,entry (GuardSeek.blocks d) 0,instruction (GuardSeek.blocks d)⟩
def outside (d : Bool) : Routine R F := .seq 5 ((enter d).code 5) (.seq 5 ((seek d).bank 182) ((leave d).code 5))
def select (d : Bool) : Routine R F := .branch (.equal (lost d) 5) (outside d) ((assign (.copy (lost d) (answer d)) : Code).code 5)

def Preserved (d : Bool) (s t : Mem) := t.heap=s.heap ∧ ∀ i : Reg,
  i∉([0,4,58,59,answer d] : List Reg) → t.reg i=s.reg i

theorem select_runs (d : Bool) {a b : End} (ss : Sites table a b) (loc : End→ℕ) (s : Mem) (xs : List (GuardSeek.Row S V G))
    {x center : ℝ} (slot : Slot d ss loc x (s.reg (lost d))) (nil_ : s.reg 5=.nil)
    (ord : key d x<key d center) (dom : x∈Icc a.point.1 b.point.1)
    (inner : InnerSpan (UpperChain Prior) center) (above : roof (UpperChain S) center<roof (UpperChain Prior) center)
    (elig : ∃ p∈a::ss.records,key d (face d p).1≤key d x)
    (apart : (ss.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields ss.certs ss.equalities) (forwardZone S V G))
    (wing : x∈forwardZone S V G → ∀ p,Nearest d ss.certs ss.equalities p x →
      ∀ z,key d z∈Ioo (key d p.point.1) (key d x) → z∈forwardZone S V G)
    (bound : ∃ z∈fields ss.certs ss.equalities,key d x≤key d z.1)
    (start : x∈forwardZone S V G → s.reg (firstRow d)=GuardSeek.head xs ∧ GuardSeek.Thread s.heap d loc xs ∧
      GuardSeek.Indexed d ss.certs ss.equalities xs x) :
    ∃ t p,(select d).Runs s t 115 s.size ∧ Preserved d s t ∧ t.reg (answer d)=.ptr (loc p) ∧
      Choice d ss.certs ss.equalities x center p := by
  obtain ⟨_,choice⟩ := ss.choose d x center ord dom inner above elig
  cases choice with
  | inside e inc arc close neg =>
    have val := slot.2 e neg close
    have test : (Comparison.equal (lost d) 5).target s=some false := by simp [Comparison.target,val,nil_]
    let u := s.put (answer d) (s.reg (lost d))
    have cp : (assign (.copy (lost d) (answer d)) : Code).exec s=some u := rfl
    have run := Routine.branch_runs (P:=outside d) test ((assign (.copy (lost d) (answer d)) : Code).sound 5 cp).1
    refine ⟨u,_,run.mono (by cases d <;> decide) (by simp),⟨rfl,?_⟩,?_,.inside e inc arc close neg⟩
    · intro i off;exact Function.update_of_ne (fun eq => off (by simp [eq])) ..
    · simp [u,Store.put,val]
  | outside _ sign =>
    have test : (Comparison.equal (lost d) 5).target s=some true := by simp [Comparison.target,slot.1 sign,nil_]
    let u := ((s.put 58 (s.reg 2)).put 59 (s.reg 3)).put 0 (s.reg (firstRow d))
    have en : (enter d).exec s=some u := by cases d <;> rfl
    let m := Narrow u
    obtain ⟨at_,thread,index⟩ := start sign
    obtain ⟨p,hp,pr⟩ := elig
    obtain ⟨n,q,_,walk,keep,ret,_,_,_,near⟩ := GuardSeek.guard_on d loc xs m thread (by change u.reg 0=_;exact at_)
      index ⟨p,(ss.index p).mpr hp,pr⟩ apart spacing (wing sign) bound
    let v := (⟨n.regs,n.heap⟩ : Store 10 9).extend (u.extra (R:=10) (K:=182))
    have native : (seek d).Runs (u.base (R:=10) (K:=182)) ⟨n.regs,n.heap⟩ 99 u.size :=
      ⟨entry (GuardSeek.blocks d) 4,halt _ (b:=4) rfl rfl n,walk⟩
    have bank : ((seek d).bank 182).Runs u v 99 u.size := by
      simpa only [Store.extend_base] using (seek d).bank_runs (u.extra (R:=10) (K:=182)) native
    let t := ((v.put (answer d) (v.reg 0)).put 2 (v.reg 58)).put 3 (v.reg 59)
    have ex : (leave d).exec v=some t := by cases d <;> rfl
    have full := Routine.branch_runs (Q:=(assign (.copy (lost d) (answer d)) : Code).code 5) test
      (Routine.seq_runs 5 ((enter d).sound 5 en).1 (Routine.seq_runs 5 bank ((leave d).sound 5 ex).1))
    have frame : v.heap=s.heap := keep.1
    have sv : v.size=s.size := congrArg (fun k : Storage => k.keys.card) frame
    refine ⟨t,q,full.mono (by cases d <;> decide) (by change max s.size (max s.size (max u.size v.size))≤s.size;rw [sv];simp [u,Store.size,Store.put]),
      ⟨frame,?_⟩,?_,.outside near sign⟩
    · intro i no
      by_cases two : i=2
      · subst i;cases d <;> rfl
      by_cases three : i=3
      · subst i;cases d <;> rfl
      have na : i≠answer d := fun eq => no (by simp [eq])
      have vt : t.reg i=v.reg i := by simp [t,Store.put,two,three,na]
      rw [vt]
      have uu : u.reg i=s.reg i := by
        have neq (j : Reg) (hj : j∈([0,58,59] : List Reg)) : i≠j := fun eq => no (by simp_all)
        simp [u,Store.put,neq _ (by decide : (0 : Reg)∈[0,58,59]),neq _ (by decide : (58 : Reg)∈[0,58,59]),neq _ (by decide : (59 : Reg)∈[0,58,59])]
      apply Eq.trans _ uu
      by_cases low : i.val<10
      · let j : Fin 10 := ⟨i.val,low⟩
        have eq : i=Fin.castAdd 182 j := Fin.ext rfl
        have pres : j=1 ∨ 5≤j.val := by
          have n0 : i≠0 := fun e => no (by simp [e])
          have n4 : i≠4 := fun e => no (by simp [e])
          by_cases high : (5 : ℕ) ≤ (i : ℕ)
          · exact Or.inr high
          · left;apply Fin.ext
            change i.val=1
            have num (a : Fin 192) (ne : i≠a) : i.val≠a.val := fun e => ne (Fin.ext e)
            have h0 : i.val≠0 := num 0 n0
            have h2 : i.val≠2 := num 2 two
            have h3 : i.val≠3 := num 3 three
            have h4 : i.val≠4 := num 4 n4
            omega
        rw [eq];exact (Fin.addCases_left (motive:=fun _ => Word) (left:=n.regs) (right:=u.extra (R:=10) (K:=182)) j).trans (keep.2 j pres)
      · let j : Fin 182 := ⟨i.val-10,by have bound : i.val<192 := i.isLt;omega⟩
        have eq : i=Fin.natAdd 10 j := Fin.ext (by change i.val=10+(i.val-10);omega)
        rw [eq];exact Fin.addCases_right (motive:=fun _ => Word) (left:=n.regs) (right:=u.extra (R:=10) (K:=182)) j
    · cases d <;> exact ret

end DCH.Merger.Physical.PaperReplace.WorkingGuard
