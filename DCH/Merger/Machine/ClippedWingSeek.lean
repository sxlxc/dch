module

public import DCH.Merger.Machine.ClippedMarkEntry
public import DCH.Merger.OldClipWings
import Mathlib.Tactic

/-! Seek the two old exterior vertices from the actual projected pivot
finger. The left thread runs backwards and the right thread forwards.
Together the scans visit at most eighteen old interior vertices and the
two stopping guards. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def scanReg (right : Bool) : Reg := if right then 174 else 173
def boundReg (right : Bool) : Reg := if right then 180 else 179
def edgeField (right : Bool) : Fin 9 := if right then 6 else 1
def priorTest (right : Bool) : Comparison R := if right then .less 176 177 else .less 177 176
def within (right : Bool) (x : ℝ) (p : Point) : Bool := if right then decide (p.1≤x) else decide (x≤p.1)
def wingTest (right : Bool) : Code :=
  .branch (.equal (scanReg right) 5) (set 178 0) <| .seq (load (scanReg right) 3 177) <|
    .seq (load (scanReg right) 5 176) <| .seq (assign (.arithmetic .mul (boundReg right) 176 176)) <|
    .branch (priorTest right) (set 178 0) (set 178 1)
def wingAdvance (right : Bool) : Code := .seq (load (scanReg right) (edgeField right) (scanReg right)) (wingTest right)
def wingLoop (right : Bool) := Routine.repeatWhile (.less 19 178) 5 ((wingAdvance right).code 5)
def seekWing (right : Bool) := Routine.seq 5 ((wingTest right).code 5) (wingLoop right)
def wingEnd (loc : Point→ℕ) (zs : List Point) := name (zs.map loc).head?
def wingFlag (right : Bool) (x : ℝ) (zs : List Point) : Word :=
  .scalar (if zs.head?.any (within right x) then 1 else 0)
def wingRegs (right : Bool) : List Reg := [scanReg right,176,177,178]

theorem wing_probe (s : Mem) (right : Bool) (loc : Point→ℕ) (x : ℝ) (zs : List Point)
    (cols : ∀p∈zs,Column s.heap (loc p) p)
    (at_ : s.reg (scanReg right)=wingEnd loc zs) (col : s.reg (boundReg right)=.scalar x) (null : s.reg 5=.nil) :
    ∃t,(wingTest right).exec s=some t ∧ t.heap=s.heap ∧ t.reg 178=wingFlag right x zs ∧
      ∀i : Reg,i≠176 → i≠177 → i≠178 → t.reg i=s.reg i := by
  cases zs with
  | nil =>
    refine ⟨s.put 178 (.scalar 0),?_,rfl,rfl,fun i _ _ h => Function.update_of_ne h ..⟩
    simp [wingTest,Script.exec,Comparison.target,at_,wingEnd,name,null,BridgeCode.set,assign,Atom.exec,Assignment.eval]
  | cons p ps =>
    obtain ⟨scale,pos,num,den⟩ := cols p List.mem_cons_self
    let b := s.put 177 (.scalar (p.1*scale))
    let c := b.put 176 (.scalar scale)
    let a := c.put 176 (.scalar (x*scale))
    let t := a.put 178 (wingFlag right x (p::ps))
    have ptr : s.reg (scanReg right)=.ptr (loc p) := at_
    have rd : (load (scanReg right) 3 177 : Code).exec s=some b := read_exec ptr num
    have pb : b.reg (scanReg right)=.ptr (loc p) := by cases right <;> simpa [b,Store.put,scanReg,Function.update] using ptr
    have ds : (load (scanReg right) 5 176 : Code).exec b=some c := read_exec pb den
    have sc : (assign (.arithmetic .mul (boundReg right) 176 176) : Code).exec c=some a := by
      cases right <;> simp [boundReg] at col <;>
        simp [a,b,c,boundReg,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update,col]
    have ne : (Comparison.equal (scanReg right) 5).target s=some false := by simp [Comparison.target,ptr,null]
    have check : (priorTest right).target a=some (!(within right x p)) := by
      cases right <;> simp [priorTest,within,Comparison.target,a,b,c,Store.put,Function.update,←decide_not,not_le,mul_lt_mul_iff_left₀ pos]
    have data : wingFlag right x (p::ps)=.scalar (if within right x p then 1 else 0) := rfl
    refine ⟨t,?_,by rfl,by simp [t,Store.put],fun i e g f => by simp [t,a,b,c,Store.put,e,g,f]⟩
    simp only [wingTest,Script.exec,ne,Option.bind_some,Bool.false_eq_true,↓reduceIte,rd,ds,sc,check]
    cases hit : within right x p <;> simp [hit,BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval,t,data]

theorem wing_loop (s : Mem) (right : Bool) (loc : Point→ℕ) (x : ℝ) (zs : List Point)
    (links : Links s.heap (edgeField right) (zs.map loc) .nil) (cols : ∀p∈zs,Column s.heap (loc p) p)
    (at_ : s.reg (scanReg right)=wingEnd loc zs) (col : s.reg (boundReg right)=.scalar x) (null : s.reg 5=.nil)
    (zero : s.reg 19=.scalar 0) (flag : s.reg 178=wingFlag right x zs) :
    let part := MarkerGap.readWhile (within right x) zs
    ∃t,(wingLoop right).Runs s t (13*part.taken.length+1) s.size ∧ t.heap=s.heap ∧
      t.reg (scanReg right)=wingEnd loc part.rest ∧ ∀i : Reg,i∉wingRegs right → t.reg i=s.reg i := by
  induction zs generalizing s with
  | nil =>
    have off : (Comparison.less 19 178).target s=some false := by norm_num [Comparison.target,zero,flag,wingFlag]
    exact ⟨s,by simpa [wingLoop,MarkerGap.readWhile] using (Routine.while_done (reg:=5) (body:=(wingAdvance right).code 5) off),rfl,at_,fun _ _ => rfl⟩
  | cons q qs ih =>
    have value : wingFlag right x (q::qs)=.scalar (if within right x q then 1 else 0) := rfl
    cases h : within right x q with
    | false =>
      have off : (Comparison.less 19 178).target s=some false := by norm_num [Comparison.target,zero,flag,value,h]
      exact ⟨s,by simpa [wingLoop,MarkerGap.readWhile,h] using (Routine.while_done (reg:=5) (body:=(wingAdvance right).code 5) off),rfl,by simpa [MarkerGap.readWhile,h] using at_,fun _ _ => rfl⟩
    | true =>
      have on : (Comparison.less 19 178).target s=some true := by norm_num [Comparison.target,zero,flag,value,h]
      let a := s.put (scanReg right) (wingEnd loc qs)
      have rd : (load (scanReg right) (edgeField right) (scanReg right) : Code).exec s=some a := read_exec at_ links.1
      have safe (i : Reg) (m : i∉wingRegs right) : a.reg i=s.reg i :=
        Function.update_of_ne (fun (e : i=scanReg right) => m (by simp [wingRegs,e])) ..
      have next : a.reg (scanReg right)=wingEnd loc qs := by simp [a,Store.put]
      obtain ⟨b,probe,heap,bit,regs⟩ := wing_probe a right loc x qs (fun p m => cols p (.tail _ m)) next
        ((safe _ (by cases right <;> decide)).trans col) ((safe _ (by cases right <;> decide)).trans null)
      have step : (wingAdvance right).exec s=some b := by simp only [wingAdvance,Script.exec,rd,Option.bind_some,probe]
      have held (i : Reg) (m : i∉wingRegs right) : b.reg i=s.reg i := (regs i (fun e => m (by simp [wingRegs,e])) (fun e => m (by simp [wingRegs,e]))
        (fun e => m (by simp [wingRegs,e]))).trans (safe i m)
      obtain ⟨t,trace,endHeap,dst,keep⟩ := ih b (heap ▸ links.2) (fun p m => heap ▸ cols p (.tail _ m))
        ((regs _ (by cases right <;> decide) (by cases right <;> decide) (by cases right <;> decide)).trans next) ((held _ (by cases right <;> decide)).trans col)
        ((held _ (by cases right <;> decide)).trans null) ((held _ (by cases right <;> decide)).trans zero) bit
      have sz : b.size=s.size := congrArg (fun h => h.keys.card) heap
      refine ⟨t,(Routine.while_step on ((wingAdvance right).sound 5 step).1 trace).mono ?_ (by simp [sz]),endHeap.trans heap,
        by simpa [MarkerGap.readWhile,h] using dst,fun i m => (keep i m).trans (held i m)⟩
      simp only [MarkerGap.readWhile,h,ite_true,List.length_cons,Nat.mul_add]
      have bound : (wingAdvance right).cost≤11 := by cases right <;> decide
      omega

theorem seek_wing (s : Mem) (right : Bool) (loc : Point→ℕ) (x : ℝ) (zs : List Point)
    (links : Links s.heap (edgeField right) (zs.map loc) .nil) (cols : ∀p∈zs,Column s.heap (loc p) p)
    (at_ : s.reg (scanReg right)=wingEnd loc zs) (col : s.reg (boundReg right)=.scalar x) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    let part := MarkerGap.readWhile (within right x) zs
    ∃t,(seekWing right).Runs s t (13*part.visits) s.size ∧ t.heap=s.heap ∧
      t.reg (scanReg right)=wingEnd loc part.rest ∧ ∀i : Reg,i∉wingRegs right → t.reg i=s.reg i := by
  obtain ⟨u,probe,heap,flag,regs⟩ := wing_probe s right loc x zs cols at_ col null
  obtain ⟨t,loop_,endHeap,ret,held⟩ := wing_loop u right loc x zs (heap ▸ links) (heap ▸ cols)
    ((regs _ (by cases right <;> decide) (by cases right <;> decide) (by cases right <;> decide)).trans at_)
    ((regs _ (by cases right <;> decide) (by cases right <;> decide) (by cases right <;> decide)).trans col)
    ((regs 5 (by decide) (by decide) (by decide)).trans null) ((regs 19 (by decide) (by decide) (by decide)).trans zero) flag
  have full := Routine.seq_runs 5 ((wingTest right).sound 5 probe).1 loop_
  have sz : u.size=s.size := congrArg (fun h => h.keys.card) heap
  refine ⟨t,full.mono ?_ (by simp [sz]),endHeap.trans heap,ret,?_⟩
  · have visits := (MarkerGap.readWhile_cost (within right x) zs).2
    have check : (wingTest right).cost≤11 := by cases right <;> decide
    omega
  · intro i m
    exact (held i m).trans (regs i (fun e => m (by simp [wingRegs,e])) (fun e => m (by simp [wingRegs,e])) (fun e => m (by simp [wingRegs,e])))

def guardReg (right : Bool) : Reg := if right then 8 else 7
def guardColumn (right : Bool) : Code :=
  .branch (.equal (guardReg right) 5) (getX 0 (boundReg right)) (getX (guardReg right) (boundReg right))
def wingBounds : Code := .seq (guardColumn false) (guardColumn true)
def seekSlab := Routine.seq 5 (wingBounds.code 5) (Routine.seq 5 (seekWing false) (seekWing true))
def oldWingHeads (d : Bool) := Routine.seq 5 ((lookup d).code 5) seekSlab

variable {was : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir lh rh : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
local notation "V" => List.toFinset (Inputs.side I d)
local notation "S" => List.toFinset (Inputs.side I (!d))

private theorem guard_payload (post : SplicePost was t I d p L dir lh rh A B es xs slots) (g : Bool) (p : Point)
    (e : Capture.chosen post.view g=some p) :
    ∃z : Cell,Capture.nearAt post.guards.before post.guards.after_ g=some z ∧ z.point=p ∧ HasPayload t.heap z := by
  obtain ⟨z,near,point⟩ := Option.map_eq_some_iff.mp ((post.neighbors g).trans e)
  have member : z∈post.chain d := by
    simp only [SplicePost.chain,Capture.patched,ite_true,List.mem_append]
    cases g
    · exact .inl (.inl (List.mem_of_getLast? near))
    · exact .inr (List.mem_of_mem_head? near)
  obtain ⟨m,heap,state⟩ := post.staged
  have chain : Thread m.heap (headers lh rh d) (post.chain d) := by cases d <;> first | exact state.roots.leftSource | exact state.roots.rightSource
  exact ⟨z,near,point,heap ▸ Chain.hasPayload chain.cells member⟩

private theorem read_guard_column (post : SplicePost was t I d p L dir lh rh A B es xs slots)
    (u : Mem) (heap : u.heap=t.heap) (low : ∀i : Reg,i.val<170 → u.reg i=t.reg i) (g : Bool) :
    let point := (Capture.chosen post.view g).getD post.view.old
    ∃z,(guardColumn g).exec u=some z ∧ z.heap=u.heap ∧ z.reg (boundReg g)=.scalar point.1 ∧
      ∀i : Reg,i≠boundReg g → z.reg i=u.reg i := by
  let near := Capture.nearAt post.guards.before post.guards.after_ g
  have arg : u.reg (guardReg g)=word near := by
    cases g
    · exact (low _ (by decide)).trans post.ports.2.2.1
    · exact (low _ (by decide)).trans post.ports.2.2.2.1
  have nul : u.reg 5=.nil := (low _ (by decide)).trans post.ports.2.2.2.2.2.2.2.2.2.1
  cases own : Capture.chosen post.view g with
  | none =>
    have near_ : near=none := Option.map_eq_none_iff.mp ((post.neighbors g).trans own)
    have test : (Comparison.equal (guardReg g) 5).target u=some true := by simp [Comparison.target,arg,near_,word,nul]
    obtain ⟨b,pt⟩ := post.oldPublic p (post.guards.publicCut ▸ List.mem_append_right _ List.mem_cons_self)
    let z := (u.put (boundReg g) (.ptr b)).put (boundReg g) (.scalar p.1)
    have get : (getX 0 (boundReg g)).exec u=some z := getX_exec (heap ▸ pt) ((low _ (by decide)).trans post.retiring.1)
    refine ⟨z,by simp only [guardColumn,Script.exec,test,Option.bind_some,↓reduceIte,get],rfl,?_,fun i ne =>
      (Function.update_of_ne ne ..).trans (Function.update_of_ne ne ..)⟩
    simp [z,Store.put,post.old]
  | some p' =>
    obtain ⟨a,located,point,pt⟩ := guard_payload post g p' own
    have ptr : u.reg (guardReg g)=.ptr a.addr := by simpa [near,located,word] using arg
    have test : (Comparison.equal (guardReg g) 5).target u=some false := by simp [Comparison.target,ptr,nul]
    let z := (u.put (boundReg g) (.ptr a.base)).put (boundReg g) (.scalar a.point.1)
    have get : (getX (guardReg g) (boundReg g)).exec u=some z := getX_exec (heap ▸ pt) ptr
    refine ⟨z,by simp only [guardColumn,Script.exec,test,Option.bind_some,Bool.false_eq_true,↓reduceIte,get],rfl,?_,fun i ne =>
      (Function.update_of_ne ne ..).trans (Function.update_of_ne ne ..)⟩
    simp [z,Store.put,point]

/-- The true exterior splice handles on both sides come from the original
clipped index and the staged source neighbors. The bound is independent
of the length of either exterior tail. -/
theorem old_wing_heads (post : SplicePost was t I d p L dir lh rh A B es xs slots) {H : Finset Shortcut}
    (c : ApplyShortcuts.Cursor) (view : c.view L=post.view) (rep : ApplyShortcuts.Rep S V H c.chain)
    (idx : Resident was d V H c.chain (SharedHandle.Alignment.locate es) (SharedHandle.Creation.footprint dir lh rh A B es))
    (columns : ∀z∈UpperChain (discretize V H),Column was (idx.loc z) z)
    :
    let l := post.view.leftEnd.getD post.view.old
    let r := post.view.rightEnd.getD post.view.old
    ∃ (w : Mem) (g : Wings (discretize V H) l.1 r.1),(oldWingHeads d).Runs t w 292 t.size ∧ w.heap=t.heap ∧
      w.reg 173=wingEnd idx.loc g.left ∧ w.reg 174=wingEnd idx.loc g.right ∧ w.reg 179=.scalar l.1 ∧ w.reg 180=.scalar r.1 ∧
      ∀i : Reg,i.val<170 → w.reg i=t.reg i := by
  let l := post.view.leftEnd.getD post.view.old
  let r := post.view.rightEnd.getD post.view.old
  have center : c.center∈c.chain := by simp [ApplyShortcuts.Cursor.chain]
  have prev : c.center.p=p := (congrArg SpliceView.old view).trans post.old
  have zero := post.ports.2.2.2.2.2.2.2.2.1
  have nil_ := post.ports.2.2.2.2.2.2.2.2.2.1
  obtain ⟨u,cursor,first,heap,beginL,beginR,linksL,linksR,keep⟩ := from_room post t rfl rfl nil_ rep idx _ center prev
  obtain ⟨e,one,he,loArg,safeE⟩ := read_guard_column post u heap keep false
  have eLow (i : Reg) (hi : i.val<170) : e.reg i=t.reg i :=
    (safeE _ (by intro eq;subst i;contradiction)).trans (keep i hi)
  obtain ⟨f,two,hf,hiArg,safeF⟩ := read_guard_column post e (he.trans heap) eLow true
  have bounds : wingBounds.exec u=some f := by simp only [wingBounds,Script.exec,one,two,Option.bind_some]
  have common := hf.trans he
  have leftArg : f.reg 179=.scalar l.1 := (safeF 179 (by decide)).trans loArg
  have rightArg : f.reg 180=.scalar r.1 := hiArg
  have fLow (i : Reg) (a : i≠179) (b : i≠180) : f.reg i=u.reg i := (safeF i b).trans (safeE i a)
  have allCols {z : Point} (hit : z∈UpperChain (discretize V H)) : Column u.heap (idx.loc z) z := by
    obtain ⟨scale,pos,num,den⟩ := columns z hit
    exact ⟨scale,pos,heap ▸ post.privateRows _ (idx.privateChain z hit) 3 _ num,heap ▸ post.privateRows _ (idx.privateChain z hit) 5 _ den⟩
  have axis : c.center.p.1=post.view.old.1 := congrArg (fun v : SpliceView => v.old.1) view
  have within_ : c.center.p.1∈Set.Icc l.1 r.1 := by
    rw [axis]
    constructor
    · cases edge : post.view.leftEnd with
      | none => simp [l,edge]
      | some left => simpa only [l,edge,Option.getD_some] using (post.valid.old_left_link edge).2.2.1.le
    · cases edge : post.view.rightEnd with
      | none => simp [r,edge]
      | some right => simpa only [r,edge,Option.getD_some] using (post.valid.old_right_link edge).2.2.1.le
  obtain ⟨⟨g,lo,hi⟩,count⟩ := cutWings_spec cursor within_
  have limit := old_center_ends c L rep
  rw [view] at limit
  have leftCols (z) (mem : z∈cursor.before) := allCols (z:=z) (by rw [cursor.repr];exact List.mem_append_left _ (List.mem_reverse.mpr mem))
  have rightCols (z) (mem : z∈cursor.after) := allCols (z:=z) (by rw [cursor.repr];exact List.mem_append_right _ mem)
  obtain ⟨v,leftSeek,unchanged,land,held⟩ := seek_wing f false idx.loc l.1 cursor.before (common ▸ linksL) (common ▸ leftCols)
    ((fLow _ (by decide) (by decide)).trans beginL) leftArg ((fLow _ (by decide) (by decide)).trans ((keep 5 (by decide)).trans nil_))
    ((fLow _ (by decide) (by decide)).trans ((keep 19 (by decide)).trans zero))
  have vCols (z) (mem : z∈cursor.after) : Column v.heap (idx.loc z) z := unchanged ▸ common ▸ rightCols z mem
  obtain ⟨w,rightSeek,h',other,last⟩ := seek_wing v true idx.loc r.1 cursor.after (unchanged ▸ common ▸ linksR) vCols
    ((held 174 (by decide)).trans ((fLow _ (by decide) (by decide)).trans beginR)) ((held 180 (by decide)).trans rightArg)
    ((held 5 (by decide)).trans ((fLow _ (by decide) (by decide)).trans ((keep 5 (by decide)).trans nil_)))
    ((held 19 (by decide)).trans ((fLow _ (by decide) (by decide)).trans ((keep 19 (by decide)).trans zero)))
  have full := Routine.seq_runs 5 first (Routine.seq_runs 5 (wingBounds.sound 5 bounds).1 (Routine.seq_runs 5 leftSeek rightSeek))
  have uSize : u.size=t.size := congrArg (fun h => h.keys.card) heap
  have fSize : f.size=u.size := congrArg (fun h => h.keys.card) common
  have vSize : v.size=f.size := congrArg (fun h => h.keys.card) unchanged
  have lt (i j : Reg) (low : i.val<170) (high : 170≤j.val) : i≠j := fun eq => (low.trans_le high).ne (congrArg Fin.val eq)
  have m (i : Reg) (low : i.val<170) (r : Bool) : i∉wingRegs r := by
    simp only [wingRegs,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨lt _ _ low (by cases r <;> decide),lt _ _ low (by decide),lt _ _ low (by decide),lt _ _ low (by decide)⟩
  refine ⟨w,g,full.mono ?_ (by omega),h'.trans (unchanged.trans (common.trans heap)),lo ▸ (last 173 (by decide)).trans land,hi ▸ other,
    (last 179 (by decide)).trans ((held 179 (by decide)).trans leftArg),
    (last 180 (by decide)).trans ((held 180 (by decide)).trans rightArg),?_⟩
  · change (MarkerGap.readWhile (within false l.1) cursor.before).visits+(MarkerGap.readWhile (within true r.1) cursor.after).visits=_ at count
    change (centerPart (UpperChain (discretize V H)) l.1 r.1).length≤18 at limit
    change 19+1+(9+1+(13*_+1+13*_))≤292
    omega
  · intro i low
    exact (last i (m _ low true)).trans ((held i (m _ low false)).trans
      ((fLow _ (lt i 179 low (by decide)) (lt i 180 low (by decide))).trans (keep i low)))


end DCH.Merger.Physical.PaperReplace.ClippedLookup
