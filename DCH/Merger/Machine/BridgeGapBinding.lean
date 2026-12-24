module

public import DCH.Merger.Machine.BridgeGapRefresh

/-! Dispatch the gap after orienting the source headers. A new public
edge runs FindBridge. A surviving edge gets fresh gap faces exactly
when the old equality list is nonempty. A preexisting gap keeps its
original facing shells. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.GapBinding
open PointerMachine FingerTree.Code SourceSplice Overlay Capture Retarget
open scoped Classical

def hasOld : Code := .branch (.equal 20 5) (assign (.copy 21 18)) (assign (.copy 20 18))
def renew (f : Fin 9) : Routine R F := .seq 5 (hasOld.code 5) (.branch (.equal 18 5) (.skip R F) (refresh f))
def separated (f : Fin 9) : Routine (R+R) F := .seq (low 5) ((gapProbe.code 5).bank R) <|
  .seq (low 5) ((faceGap.code 5).bank R) (.branch (.equal (low 18) (low 5)) ((renew f).bank R) rememberBridge)

def separatedTime (f : Fin 9) (job : Option ExecutedSearch) := gapProbe.cost+faceGap.cost+3+
  (job.map (fun w => recordCost+searchCost w.departed.length)).getD (hasOld.cost+2+refreshTime f)

private theorem has_old (s : Mem) (fw bw : Word) (a : s.reg 20=fw) (b : s.reg 21=bw) (n : s.reg 5=.nil) :
    hasOld.exec s=some (s.put 18 (if fw=.nil then bw else fw)) := by
  by_cases empty : fw=.nil <;> simp [hasOld,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,a,b,n,empty]

private theorem empty_heads (fs bs : List (ℕ×Tagged)) :
    (if nextAt (fs.map Prod.fst) .nil=.nil then nextAt (bs.map Prod.fst) .nil else nextAt (fs.map Prod.fst) .nil)=.nil ↔ fs++bs=[] := by
  cases fs <;> cases bs <;> simp [nextAt]

theorem needed_of_active {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post) {e : Point×Point} {z : Tagged}
    (assigned : Assigned (I.replace d p L) z e) (on_ : activeTag pre.getLast? post.head? z) :
    Needed I (I.replace d p L) post e := by
  let J := I.replace d p L
  refine ⟨(activeTag_iff legal gone cut assigned).mp on_,assigned.1,?_⟩
  rcases assigned.2.2 with f|r
  · have no : e.2∉J.left := fun h => f.2.2.2 (List.mem_toFinset.mpr h)
    change e.1∉J.side (chooseSide J e.2);simpa [chooseSide,Inputs.side,no] using f.2.1
  · have yes : e.2∈J.left := List.mem_toFinset.mp r.2.2.1
    change e.1∉J.side (chooseSide J e.2);simpa [chooseSide,Inputs.side,yes] using r.2.1

theorem separated_run {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L)) (s : Mem) (g : Bool) (bank : Bool→List Saved)
    {xs ys : List Cell} {a b : Cell} {lh rh : ℕ} (left : Thread s.heap lh (xs++[a])) (right : Thread s.heap rh (b::ys))
    (lp : (xs++[a]).map Cell.point=UpperChain ((I.replace d p L).side g).toFinset)
    (rp : (b::ys).map Cell.point=UpperChain ((I.replace d p L).side (!g)).toFinset)
    (split : a.point.1<b.point.1) (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (gl : s.reg 1=word lo) (gh : s.reg 3=word hi) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (hdrL : s.reg 16=.ptr lh) (hdrR : s.reg 17=.ptr rh) (lv : ∀ c∈lo,HasPayload s.heap c) (rv : ∀ c∈hi,HasPayload s.heap c)
    (lsaved : SavedRows s false (xs++[a]) (bank g)) (rsaved : SavedRows s true (b::ys) (bank (!g)))
    (loc : Point→ℕ) (room : Point→Bool→ℕ) (old : OldContacts I s.heap loc room p) (cell : Point→Cell)
    (public_ : ∀ u∈I.visible,(cell u).point=u ∧ (cell u).addr=loc u ∧ HasPayload s.heap (cell u))
    (fs bs : List (ℕ×Tagged)) (f : Fin 9) (rows : RetiredRows I (I.replace d p L) s.heap loc fs bs f)
    (fw : s.reg 20=nextAt (fs.map Prod.fst) .nil) (bw : s.reg 21=nextAt (bs.map Prod.fst) .nil)
    (backL : ∀ c∈xs++[a],read s.heap c.addr 2=some (.ptr (loc c.point)))
    (backR : ∀ c∈b::ys,read s.heap c.addr 2=some (.ptr (loc c.point))) (live : ∀ c∈b::ys,loc c.point∈s.heap.keys)
    (slotL : ∀ c∈xs++[a],Room s.heap loc room c.point) (slotR : ∀ c∈b::ys,Room s.heap loc room c.point)
    (apart : ∀ v∈xs++[a],∀ w∈b::ys,room v.point true≠room w.point false) (extra : Reg→Word) :
    let J := I.replace d p L
    ∃ (t : Wide) (job : Option ExecutedSearch) (e : Point×Point),gapPartner J e ∧
      (separated f).Runs (s.extend extra) t (separatedTime f job) s.size ∧ (job.isSome ↔ Needed I J post e) ∧
      (if job.isSome ∨ fs++bs≠[] then Updated J s.heap t.heap loc room e g a b job.isSome (xs++[a]) (b::ys) else t.heap=s.heap ∧ gapPartner I e) ∧
      ∀ w∈job,Launched J bank w ∧ w.finish=e ∧ read t.heap (loc e.2) 5=some (.ptr (loc e.1)) := by
  let J := I.replace d p L
  obtain ⟨e,u,edge,ls,rt,_,ev,probe,h,flag,fa,fb,hold⟩ := probe_separated legal gone cut g s left right lp rp (by simp) rfl split lo hi lg rg gl gh nil_ zero hdrL hdrR lv rv
  obtain ⟨⟨_,last⟩,_,first⟩ := ends_spec g lp rp (show (xs++[a]).getLast?=some a by simp) (show (b::ys).head?=some b from rfl)
  have assigned := gap_assigned J g last first split edge ls rt
  have gap : gapPartner J e := ⟨edge,assigned.2.2,g,a.point,b.point,ev,last,first,split⟩
  let v := (u.put 0 (.ptr a.addr)).put 1 (.ptr b.addr)
  have face : faceGap.exec u=some v := by simp [faceGap,Script.exec,assign,Atom.exec,Assignment.eval,fa,fb,v,Store.put]
  have keep (k : Reg) (safe : k∉[1,0,18,30,31,36,42,43]) : v.reg k=s.reg k := by
    simp only [List.mem_cons,not_or] at safe
    exact (Function.update_of_ne safe.1 ..).trans ((Function.update_of_ne safe.2.1 ..).trans
      (hold k safe.2.2.1 safe.2.2.2.1 safe.2.2.2.2.1 safe.2.2.2.2.2.1 safe.2.2.2.2.2.2.1 safe.2.2.2.2.2.2.2.1))
  have us : u.size=s.size := congrArg (fun h => h.keys.card) h
  have vs : v.size=s.size := us
  have extSize : (v.extend extra).size=s.size := us
  have n := (keep 5 (by decide)).trans nil_
  have tagFlag : v.reg 18=(if Needed I J post e then .ptr a.base else .nil) := flag
  have begin_ := (gapProbe.code 5).bank_runs extra (Script.sound _ 5 probe).1
  have stage := (faceGap.code 5).bank_runs extra (Script.sound _ 5 face).1
  by_cases need : Needed I J post e
  · have go : (Comparison.equal (low 18) (low 5)).target (v.extend extra)=some false := by
      change (Comparison.equal 18 5).target v=some false;simp [Comparison.target,tagFlag,n,need]
    have banks (j f : Bool) := keep (headReg j f) (by cases j <;> cases f <;> decide)
    obtain ⟨w,t,x,y,fin,origin,run,m1,m2,px,py,heap,link,out,inc,va,vb⟩ := publish_call ev ((side_union J g).symm ▸ edge) ls rt ((side_union J g).symm ▸ newGP.triples)
      v loc room (h ▸ left) (h ▸ right) lp rp (beforeL:=xs) (afterL:=[]) (beforeR:=[]) (afterR:=ys)
      ⟨lsaved.fits,lsaved.live,lsaved.sep,fun f => h ▸ lsaved.rows f,fun f => (banks false f).trans (lsaved.heads f)⟩
      ⟨rsaved.fits,rsaved.live,rsaved.sep,fun f => h ▸ rsaved.rows f,fun f => (banks true f).trans (rsaved.heads f)⟩ rfl rfl
      ((keep 16 (by decide)).trans hdrL) ((keep 17 (by decide)).trans hdrR) (h ▸ backL) (h ▸ backR) (h ▸ live) (h ▸ slotL) (h ▸ slotR) apart extra
    have full := Routine.seq_runs (low 5) begin_ (Routine.seq_runs (low 5) stage (Routine.branch_runs (P:=(renew f).bank R) (Q:=rememberBridge) go run))
    refine ⟨t,some w,e,gap,full.mono (by simp only [separatedTime,Option.map_some,Option.getD_some];omega) (by simp [us,vs,extSize]),by simpa using need,?_,?_⟩
    · simp only [Option.isSome_some,true_or,ite_true];exact ⟨⟨x,y,px,py,va,vb,out,inc,h ▸ heap⟩,fun _ => ⟨x,m1,y,m2,px,py,out.target,inc.target⟩⟩
    · intro j m;obtain rfl := Option.some.inj m
      exact ⟨⟨g,a.point,b.point,origin,fin ▸ ev,fin ▸ ls,fin ▸ rt⟩,fin,link⟩
  · have stop : (Comparison.equal (low 18) (low 5)).target (v.extend extra)=some true := by
      change (Comparison.equal 18 5).target v=some true;simp [Comparison.target,tagFlag,n,need]
    have inactive : ¬activeTag pre.getLast? post.head? (gapColumn a.point) := fun act => need (needed_of_active legal gone cut assigned act)
    let fwWord := nextAt (fs.map Prod.fst) .nil
    let bwWord := nextAt (bs.map Prod.fst) .nil
    let m := v.put 18 (if fwWord=.nil then bwWord else fwWord)
    have staged : hasOld.exec v=some m := has_old v fwWord bwWord ((keep 20 (by decide)).trans fw) ((keep 21 (by decide)).trans bw) n
    have noM : m.reg 5=.nil := n
    have ms : m.size=s.size := vs
    have hM : m.heap=s.heap := h
    by_cases empty : fs++bs=[]
    · have skip : (Comparison.equal 18 5).target m=some true := by
        have eq := (empty_heads fs bs).mpr empty
        change m.reg 18=.nil at eq
        simp [Comparison.target,noM,eq]
      have work := Routine.seq_runs 5 (Script.sound _ 5 staged).1 (Routine.branch_runs (P:=Routine.skip R F) (Q:=refresh f) skip (Routine.skip_runs m))
      have run := Routine.seq_runs (low 5) begin_ (Routine.seq_runs (low 5) stage
        (Routine.branch_runs (P:=(renew f).bank R) (Q:=rememberBridge) stop ((renew f).bank_runs extra work)))
      obtain ⟨edge_,mixed⟩ := outside_edge legal gone cut newDis assigned inactive
      have no : I.eventSet=∅ := by
        have tags := rows.tags.symm
        rw [empty,List.map_nil,List.toFinset_nil,gap_no_events legal.result newGP newDis gap,Finset.sdiff_empty] at tags
        exact tags
      exact ⟨m.extend extra,none,e,gap,run.mono (by simp only [separatedTime,Option.map_none,Option.getD_none];omega)
        (by simp [us,vs,extSize,ms]),by simp [need,J] at *,by simp [empty];exact ⟨hM,gap_old_or_event ok oldGP dis edge_ mixed no⟩,by simp⟩
    · have act : (Comparison.equal 18 5).target m=some false := by
        have ne := (empty_heads fs bs).not.mpr empty
        change m.reg 18≠.nil at ne
        simp [Comparison.target,noM,ne]
      obtain ⟨t,call,updated⟩ := refresh_run ok legal gone cut oldGP newGP dis newDis m loc room (hM ▸ old) cell (hM ▸ public_) fs bs f (hM ▸ rows)
        ((keep 20 (by decide)).trans fw) ((keep 21 (by decide)).trans bw) n g a b rfl rfl (hM ▸ Chain.hasPayload left.cells (by simp))
        assigned inactive ls rt ev gap empty (xs++[a]) (b::ys)
      have work := Routine.seq_runs 5 (Script.sound _ 5 staged).1 (Routine.branch_runs (P:=Routine.skip R F) (Q:=refresh f) act call)
      have run := Routine.seq_runs (low 5) begin_ (Routine.seq_runs (low 5) stage
        (Routine.branch_runs (P:=(renew f).bank R) (Q:=rememberBridge) stop ((renew f).bank_runs extra work)))
      rw [hM] at updated
      exact ⟨t.extend extra,none,e,gap,run.mono (by simp only [separatedTime,Option.map_none,Option.getD_none];omega)
        (by simp [us,vs,extSize,ms]),by simp [need,J] at *,by simp [empty];exact updated,by simp⟩

end DCH.Merger.Physical.BridgeCode.GapBinding
