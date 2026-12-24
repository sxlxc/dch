module

public import DCH.Merger.Machine.BridgeNative
public import DCH.Merger.Machine.BridgeInitialize

/-! Materializing a bypass from its two saved source shell pointers
costs one fresh private row and a fixed number of instructions. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open Publish (Allocated)
open scoped Classical

theorem payload_lift {a h k ids} (al : Allocated h k ids) (live : HasPayload h a) : HasPayload k a := by
  obtain ⟨row,r,lk,x,y⟩ := live
  exact ⟨allocated_read al row,r,al.lookup lk,x,y⟩

theorem directory_lift {h k ids es} (al : Allocated h k ids) (ds : Directory h es) : Directory k es := by
  induction ds with
  | nil => exact .nil
  | cons a as src dst nxt object _ ih => exact .cons a as (allocated_read al src) (allocated_read al dst) (allocated_read al nxt) (payload_lift al object) ih

def linkBypass (side f : Bool) : Code := ops [.write 34 0 36,.write 34 1 37,.write 34 2 (headReg side f),.assignment (.copy 34 (headReg side f))]

def storeBypass (side : Bool) : Code := .seq (getX 36 30) (.seq (getX 37 31) (.branch (.less 30 31) (linkBypass side true) (linkBypass side false)))

def addBypass (side : Bool) : Routine R F := .seq 5 (allocate 34) ((storeBypass side).code 5)

def bypassRow (a b : ℕ) (tail : Word) : Fin 9→Word :=
  Function.update (Function.update (Function.update (fun _ => .nil) 0 (.ptr a)) 1 (.ptr b)) 2 tail

theorem linking (s : Mem) (side f : Bool) {i a b} {h : Storage} (heap : s.heap=h.insert i (fun _ => .nil))
    (row : s.reg 34=.ptr i) (src : s.reg 36=.ptr a) (dst : s.reg 37=.ptr b) :
    let out := s.put (headReg side f) (.ptr i)
    (linkBypass side f).exec s=some {out with heap:=h.insert i (bypassRow a b (s.reg (headReg side f)))} := by
  simp [linkBypass,ops,Script.exec,Atom.exec,Assignment.eval,heap,row,src,dst,bypassRow,Store.put]

theorem addBypass_frame {s : Mem} {a b : Cell} (side : Bool) (src : s.reg 36=.ptr a.addr) (dst : s.reg 37=.ptr b.addr)
    (payloadA : HasPayload s.heap a) (payloadB : HasPayload s.heap b) (ne : a.point.1≠b.point.1)
    (rows : List Saved) (current : ∀ f,Directory s.heap (savedArcs rows f)) (heads : ∀ f,s.reg (headReg side f)=firstArc (savedArcs rows f)) :
    let e : Saved := ⟨fresh s,a,b⟩
    ∃ u,(addBypass side).Runs s u (1+1+(storeBypass side).cost) (s.size+1) ∧ Allocated s.heap u.heap [e.row] ∧
      (∀ f,Directory u.heap (savedArcs (e::rows) f) ∧ u.reg (headReg side f)=firstArc (savedArcs (e::rows) f)) ∧
      (∀ f,u.reg (headReg (!side) f)=s.reg (headReg (!side) f)) ∧
      ∀ r : Reg,r∉[24,25,26,27,30,31,34] → u.reg r=s.reg r := by
  let i := fresh s
  let n := allocation s 34
  let f := decide (a.point.1<b.point.1)
  let key := headReg side f
  let x := (n.put 30 (.ptr a.base)).put 30 (.scalar a.point.1)
  let y := (x.put 31 (.ptr b.base)).put 31 (.scalar b.point.1)
  have alloc : Allocated s.heap n.heap [i] := .push .nil _ _ (fresh_unused s)
  have gA : (getX 36 30).exec n=some x := getX_exec (payload_lift alloc payloadA) src
  have gB : (getX 37 31).exec x=some y := getX_exec (payload_lift alloc payloadB) dst
  have oldHead : y.reg key=s.reg key := by cases side <;> cases h : f <;> simp [key,y,x,n,allocation,h,Store.put,headReg,Function.update]
  let row := bypassRow a.addr b.addr (s.reg key)
  let u : Mem := {y.put key (.ptr i) with heap:=s.heap.insert i row}
  have linked : (linkBypass side f).exec y=some u := by simpa only [u,row,show y.reg (headReg side f)=s.reg key from oldHead] using (linking y side f (h:=s.heap) (i:=i) rfl rfl src dst)
  have act : (storeBypass side).exec n=some u := by
    have flag : (Comparison.less 30 31).target y=some f := by simp [Comparison.target,y,x,f,Store.put,Function.update]
    simp only [storeBypass,Script.exec,gA,Option.bind_some,gB,flag]
    cases h : f <;> simpa only [h,Bool.false_eq_true,↓reduceIte] using linked
  have ⟨code,sz⟩ := (storeBypass side).sound 5 act
  have cost := Routine.seq_runs 5 (allocate_runs s 34) code
  have al : Allocated s.heap u.heap [i] := .push .nil _ _ (fresh_unused s)
  have full (g : Bool) : ((⟨i,a,b⟩ : Saved).directed g) ↔ g=f := by
    cases g <;> simp [Saved.directed,f];exact ⟨fun z => z.le,fun z => lt_of_le_of_ne z ne.symm⟩
  have eqReg (g) (eq : g≠f) : u.reg (headReg side g)=s.reg (headReg side g) := by
    cases side <;> cases g <;> cases h : f <;> simp_all [u,key,y,x,n,allocation,Store.put,headReg,Function.update]
  have back (g) : u.reg (headReg (!side) g)=s.reg (headReg (!side) g) := by
    cases side <;> cases g <;> cases h : f <;> simp [u,key,y,x,n,allocation,h,Store.put,headReg,Function.update]
  have stable (r : Reg) (safe : r∉[24,25,26,27,30,31,34]) : u.reg r=s.reg r := by
    have k : r≠key := by cases side <;> cases o : f <;> simp_all [key,headReg]
    simp only [List.mem_cons,not_or] at safe
    simp [u,Store.put,k,y,x,n,allocation,safe]
  refine ⟨u,cost.mono le_rfl (by simp [n,allocation,Store.size,insertKeys,Finset.card_insert_of_notMem (fresh_unused s)]),al,?_,back,stable⟩
  intro g
  change Directory u.heap (savedArcs ((⟨i,a,b⟩ : Saved)::rows) g) ∧ u.reg (headReg side g)=firstArc (savedArcs ((⟨i,a,b⟩ : Saved)::rows) g)
  by_cases same : g=f
  · subst g
    have dir := (full f).mpr rfl
    have out : Directory u.heap ((⟨i,a,b⟩ : Saved).arc::savedArcs rows f) := by
      apply Directory.cons
      · simp [u,row,Saved.arc,bypassRow,FingerTree.Code.read,Function.update]
      · simp [u,row,Saved.arc,bypassRow,FingerTree.Code.read,Function.update]
      · simp [u,row,Saved.arc,bypassRow,FingerTree.Code.read,Function.update,key,heads]
      · exact payload_lift al payloadB
      · exact directory_lift al (current f)
    refine ⟨by simpa [savedArcs,dir] using out,?_⟩
    rw [show savedArcs ((⟨i,a,b⟩ : Saved)::rows) f=(⟨i,a,b⟩ : Saved).arc::savedArcs rows f by simp [savedArcs,dir]];simp [u,key,Store.put,firstArc,Saved.arc]
  · have no := (full g).not.mpr same
    simpa [savedArcs,no] using And.intro (directory_lift al (current g)) ((eqReg g same).trans (heads g))

theorem addBypass_run {s : Mem} {a b : Cell} (side : Bool) (src : s.reg 36=.ptr a.addr) (dst : s.reg 37=.ptr b.addr)
    (payloadA : HasPayload s.heap a) (payloadB : HasPayload s.heap b) (ne : a.point.1≠b.point.1)
    (rows : List Saved) (current : ∀ f,Directory s.heap (savedArcs rows f)) (heads : ∀ f,s.reg (headReg side f)=firstArc (savedArcs rows f)) :
    let e : Saved := ⟨fresh s,a,b⟩
    ∃ u,(addBypass side).Runs s u (1+1+(storeBypass side).cost) (s.size+1) ∧ Allocated s.heap u.heap [e.row] ∧
      (∀ f,Directory u.heap (savedArcs (e::rows) f) ∧ u.reg (headReg side f)=firstArc (savedArcs (e::rows) f)) ∧
      ∀ f,u.reg (headReg (!side) f)=s.reg (headReg (!side) f) := by
  obtain ⟨u,run,alloc,dirs,back,_⟩ := addBypass_frame side src dst payloadA payloadB ne rows current heads
  exact ⟨u,run,alloc,dirs,back⟩

end DCH.Merger.Physical.BridgeCode
