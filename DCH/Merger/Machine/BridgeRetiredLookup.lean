module

public import DCH.Merger.Machine.BridgeUniquePartner
public import DCH.Merger.Machine.BridgeRetargetScan

/-! Look up an unchanged bridge above a newly emitted equality in the
certificate's two lists of retired event records. Both public handles
are recovered from the old records. The number of list iterations has
a fixed bound for every legal replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Retarget
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

def oldOwners (tag : EventTag) (link : Fin 9) : Code :=
  .seq (assign (.copy 42 47)) <| .seq (scan false tag link 12) <|
  .seq (assign (.copy 46 47)) (scan true tag link 12)

private theorem readout_append (tag x) (a b : List Arc) (held : Word×Word) :
    readout tag x (a++b) held=readout tag x b (readout tag x a held) := List.foldl_append

private theorem readout_eq (tag x) (as : List Arc) (initial result : Word×Word)
    (agree : ∀ a∈as,tag.InSpan a.left.point a.right.point x → (.ptr a.left.addr,.ptr a.right.addr)=result)
    (found : initial=result ∨ ∃ a∈as,tag.InSpan a.left.point a.right.point x) : readout tag x as initial=result := by
  induction as generalizing initial with
  | nil => change initial=result;simpa only [List.not_mem_nil,false_and,exists_false,or_false] using found
  | cons a as ih =>
    apply ih _ (fun v m => agree v (.tail _ m))
    by_cases hit : tag.InSpan a.left.point a.right.point x
    · exact .inl (by simpa only [hit,ite_true] using agree a List.mem_cons_self hit)
    · rcases found with eq|⟨q,m,p⟩
      · exact .inl (by simpa [hit] using eq)
      · exact .inr ⟨q,(List.mem_cons.mp m).resolve_left (fun eq => hit (eq ▸ p)),p⟩

theorem paired_scan (s : Mem) (tag : EventTag) (f : Fin 9) (x d : ℝ) (pos : 0<d)
    (xs ys : List Arc) (nx : xs.length≤12) (ny : ys.length≤12) (forward_ : Links s.heap f (xs.map Arc.row) .nil)
    (backward_ : Links s.heap f (ys.map Arc.row) .nil) (first : s.reg 42=nextAt (xs.map Arc.row) .nil)
    (second : s.reg 46=nextAt (ys.map Arc.row) .nil) (one : ∀ a∈xs,a.Stored s.heap false) (two : ∀ a∈ys,a.Stored s.heap true)
    (num : s.reg 30=.scalar (x*d)) (den : s.reg 32=.scalar d) (nul : s.reg 5=.nil) :
    ∃ t,(oldOwners tag f).exec s=some t ∧ t.heap=s.heap ∧
      (t.reg 42,t.reg 43)=readout tag x (xs++ys) (s.reg 42,s.reg 43) ∧
      ∀ k,k≠47 → selectSafe k → t.reg k=s.reg k := by
  let u := s.put 47 (s.reg 42)
  have read₁ : (assign (.copy 42 47) : Code).exec s=some u := rfl
  obtain ⟨t,fw,heap,ans,regs⟩ := scan_run false tag f 12 x d pos u xs nx (rfl.trans first) forward_ one num den nul
  let v := t.put 47 (t.reg 46)
  have read₂ : (assign (.copy 46 47) : Code).exec t=some v := rfl
  have port : v.reg 47=nextAt (ys.map Arc.row) .nil := (show v.reg 47=t.reg 46 by rfl).trans
    ((regs 46 (by decide) (by unfold selectSafe;decide)).trans second)
  obtain ⟨w,bw,hw,out,keep⟩ := scan_run true tag f 12 x d pos v ys ny port (heap ▸ backward_) (fun a m => heap ▸ two a m)
    ((regs 30 (by decide) (by unfold selectSafe;decide)).trans num) ((regs 32 (by decide) (by unfold selectSafe;decide)).trans den)
    ((regs 5 (by decide) (by unfold selectSafe;decide)).trans nul)
  refine ⟨w,by simp only [oldOwners,Script.exec,read₁,read₂,fw,bw,Option.bind_some],hw.trans heap,?_,?_⟩
  · rw [readout_append];exact out.trans (congrArg (fun w => readout tag x ys w) ans)
  · intro k n h;exact (keep k n h).trans ((Function.update_of_ne n _ _).trans ((regs k n h).trans (Function.update_of_ne n _ _)))

theorem lookup_edge {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L)) {z : Tagged}
    {ans : Point×Point} (old : Adjacent (upperVertices I.points) ans.1 ans.2)
    (span : z.tag.InSpan ans.1 ans.2 z.point.1)
    (owner : ∃ u∈I.eventSet \ (I.replace d p L).eventSet,RequestQueue.partner I u=ans)
    (s : Mem) (loc : Point→ℕ) (cell : Point→Cell)
    (public_ : ∀ u∈I.visible,(cell u).point=u ∧ (cell u).addr=loc u ∧ HasPayload s.heap (cell u))
    (fs bs : List (ℕ×Tagged)) (tags : ((fs++bs).map Prod.snd).toFinset = I.eventSet \ (I.replace d p L).eventSet)
    (once : ((fs++bs).map Prod.snd).Nodup)
    (linked : ∀ rev : Bool,∀ q∈(if rev then bs else fs),NativePartners.Linked s.heap loc I.left.toFinset I.right.toFinset rev q.1 q.2)
    (f : Fin 9) (fw : Links s.heap f (fs.map Prod.fst) .nil) (bw : Links s.heap f (bs.map Prod.fst) .nil)
    (first : s.reg 42=nextAt (fs.map Prod.fst) .nil) (second : s.reg 46=nextAt (bs.map Prod.fst) .nil)
    (scale_ : ℝ) (pos : 0<scale_) (num : s.reg 30=.scalar (z.point.1*scale_)) (den : s.reg 32=.scalar scale_) (nul : s.reg 5=.nil) :
    ∃ t,((oldOwners z.tag f).code 5).Runs s t (oldOwners z.tag f).cost s.size ∧ t.heap=s.heap ∧
      t.reg 42=.ptr (loc ans.1) ∧ t.reg 43=.ptr (loc ans.2) ∧ ∀ k,k≠47 → selectSafe k → t.reg k=s.reg k := by
  let make (q : ℕ×Tagged) : Arc := ⟨q.1,cell (RequestQueue.partner I q.2).1,cell (RequestQueue.partner I q.2).2⟩
  let xs := fs.map make
  let ys := bs.map make
  have contains {q} (m : q∈fs++bs) : q.2∈I.eventSet :=
    (Finset.mem_sdiff.mp (tags ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.snd) m))).1
  have shape {q} (m : q∈fs++bs) :
      (make q).edge=RequestQueue.partner I q.2 ∧ (make q).left.addr=loc (RequestQueue.partner I q.2).1 ∧
      (make q).right.addr=loc (RequestQueue.partner I q.2).2 := by
    have edge := (RequestQueue.partner_spec ok oldGP dis (contains m)).1
    have l := public_ _ (mem_upperChain.mpr edge.1);have r := public_ _ (mem_upperChain.mpr edge.2.1)
    exact ⟨Prod.ext l.1 r.1,l.2.1,r.2.1⟩
  have rep (rev : Bool) (q : ℕ×Tagged) (m : q∈(if rev then bs else fs)) : (make q).Stored s.heap rev := by
    have used : q∈fs++bs := by cases rev;exact List.mem_append_left _ m;exact List.mem_append_right _ m
    have old := RequestQueue.partner_spec ok oldGP dis (contains used)
    obtain ⟨a,b,adj,_,span,ports⟩ := linked rev q m
    have id := event_edge_unique upperVertex_x_injective adj old.1 q.2.tag span old.2.1
    have eqL := congrArg Prod.fst id;have eqR := congrArg Prod.snd id
    have l := public_ _ (mem_upperChain.mpr old.1.1);have r := public_ _ (mem_upperChain.mpr old.1.2.1)
    refine ⟨?_,?_,l.2.2,r.2.2⟩
    · rw [show (make q).left.addr=loc (RequestQueue.partner I q.2).1 from l.2.1,←eqL]
      cases rev;exact ports.1;exact ports.2
    · rw [show (make q).right.addr=loc (RequestQueue.partner I q.2).2 from r.2.1,←eqR]
      cases rev;exact ports.2;exact ports.1
  have card := (legal.tagged_damage ok oldGP newGP dis newDis).1
  rw [←tags,List.toFinset_card_of_nodup once,List.length_map,List.length_append] at card
  have xids : xs.map Arc.row=fs.map Prod.fst := by simp [xs,List.map_map,make]
  have yids : ys.map Arc.row=bs.map Prod.fst := by simp [ys,List.map_map,make]
  obtain ⟨t,call,heap,out,regs⟩ := paired_scan s z.tag f z.point.1 scale_ pos xs ys (by simp [xs];omega) (by simp [ys];omega)
    (xids ▸ fw) (yids ▸ bw) (xids ▸ first) (yids ▸ second)
    (by rintro a m;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m;exact rep false q hq)
    (by rintro a m;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m;exact rep true q hq) num den nul
  have map_ : xs++ys=(fs++bs).map make := (List.map_append ..).symm
  have agree (a) (m : a∈xs++ys) (hit : z.tag.InSpan a.left.point a.right.point z.point.1) :
      (Word.ptr a.left.addr,Word.ptr a.right.addr)=(.ptr (loc ans.1),.ptr (loc ans.2)) := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (map_ ▸ m)
    obtain ⟨geo,l,r⟩ := shape hq
    have aedge := (RequestQueue.partner_spec ok oldGP dis (contains hq)).1
    have event : z.tag.InSpan (RequestQueue.partner I q.2).1 (RequestQueue.partner I q.2).2 z.point.1 :=
      (congrArg (fun e : Point×Point => z.tag.InSpan e.1 e.2 z.point.1) geo).mp hit
    have same := event_edge_unique upperVertex_x_injective aedge old z.tag event span
    rw [l,r];exact congrArg (fun e : Point×Point => (Word.ptr (loc e.1),Word.ptr (loc e.2))) same
  obtain ⟨u,lost,id⟩ := owner
  obtain ⟨q,m,qtag⟩ := List.mem_map.mp (List.mem_toFinset.mp (tags ▸ lost))
  have key : (make q).edge=ans := (shape m).1.trans (qtag ▸ id)
  have hit : z.tag.InSpan (make q).left.point (make q).right.point z.point.1 :=
    (congrArg (fun e : Point×Point => z.tag.InSpan e.1 e.2 z.point.1) key).mpr span
  have ok_ := readout_eq z.tag z.point.1 (xs++ys) (s.reg 42,s.reg 43) _ agree
    (.inr ⟨make q,map_ ▸ List.mem_map_of_mem (f:=make) m,hit⟩)
  obtain ⟨left,right⟩ := Prod.mk.inj (out.trans ok_)
  exact ⟨t,(Script.sound _ 5 call).1,heap,left,right,regs⟩

theorem lookup_birth {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L)) {z : Tagged}
    (born : z∈(I.replace d p L).eventSet \ I.eventSet) (inactive : ¬activeTag pre.getLast? post.head? z)
    (s : Mem) (loc : Point→ℕ) (cell : Point→Cell)
    (public_ : ∀ u∈I.visible,(cell u).point=u ∧ (cell u).addr=loc u ∧ HasPayload s.heap (cell u))
    (fs bs : List (ℕ×Tagged)) (tags : ((fs++bs).map Prod.snd).toFinset = I.eventSet \ (I.replace d p L).eventSet)
    (once : ((fs++bs).map Prod.snd).Nodup)
    (linked : ∀ rev : Bool,∀ q∈(if rev then bs else fs),NativePartners.Linked s.heap loc I.left.toFinset I.right.toFinset rev q.1 q.2)
    (f : Fin 9) (fw : Links s.heap f (fs.map Prod.fst) .nil) (bw : Links s.heap f (bs.map Prod.fst) .nil)
    (first : s.reg 42=nextAt (fs.map Prod.fst) .nil) (second : s.reg 46=nextAt (bs.map Prod.fst) .nil)
    (scale_ : ℝ) (pos : 0<scale_) (num : s.reg 30=.scalar (z.point.1*scale_)) (den : s.reg 32=.scalar scale_) (nul : s.reg 5=.nil) :
    let ans := RequestQueue.partner (I.replace d p L) z
    ∃ t,((oldOwners z.tag f).code 5).Runs s t (oldOwners z.tag f).cost s.size ∧ t.heap=s.heap ∧
      t.reg 42=.ptr (loc ans.1) ∧ t.reg 43=.ptr (loc ans.2) ∧ ∀ k,k≠47 → selectSafe k → t.reg k=s.reg k := by
  have assigned := RequestQueue.partner_spec legal.result newGP newDis (Finset.mem_sdiff.mp born).1
  exact lookup_edge ok legal oldGP newGP dis newDis (outside_edge legal gone cut newDis assigned inactive).1 assigned.2.1
    (retired_owner ok legal gone cut oldGP newGP dis newDis born inactive) s loc cell public_ fs bs tags once linked f fw bw first second
    scale_ pos num den nul

end DCH.Merger.Physical.BridgeCode.Retarget
