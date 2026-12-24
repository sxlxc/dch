module

public import DCH.Merger.Machine.BridgeExtreme

/-! From the right surviving public locator, or the two source
headers at an unbounded end, recover the first reverse cursor. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def byColumn : Code :=
  let left := assign (.copy 34 0)
  let right := assign (.copy 35 0)
  .seq (ops [.read 34 0 36,.read 35 0 37,.read 36 0 38,.read 37 0 39,.read 36 1 40,.read 37 1 41])
    (.branch (.less 38 39) right (.branch (.equal 38 39) (.branch (.less 40 41) right left) left))

def chooseLast : Code := .branch (.equal 34 5) (assign (.copy 35 0)) (.branch (.equal 35 5) (assign (.copy 34 0)) byColumn)

def maxCursor : Code := .seq (load 16 8 34) (.seq (load 17 8 35) (.seq chooseLast (.branch (.equal 0 5) .skip (load 0 2 0))))

def pubStart : Code :=
  .branch (.equal 3 5) maxCursor (.seq (assign (.copy 3 0)) (.seq backward (assign (.copy 32 0))))

def Kept (s t : Mem) := t.heap=s.heap ∧ ∀ i : Reg,i∈([1,2,3,5,19] : List Reg) → t.reg i=s.reg i

theorem chooseLast_exec {s : Mem} (a b : Option Cell) (left : s.reg 34=word a) (right : s.reg 35=word b)
    (nil_ : s.reg 5=.nil) (liveA : ∀ c∈a,HasPayload s.heap c) (liveB : ∀ c∈b,HasPayload s.heap c) :
    ∃ t,chooseLast.exec s=some t ∧ t.reg 0=word (lastOf Cell.point a b) ∧ Kept s t := by
  cases a with
  | none =>
    refine ⟨s.put 0 (s.reg 35),?_,?_,rfl,?_⟩
    · simp [chooseLast,Script.exec,Comparison.target,left,nil_,word,assign,Atom.exec,Assignment.eval]
    · simpa [Store.put,lastOf] using right
    · intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl
  | some a =>
    cases b with
    | none =>
      refine ⟨s.put 0 (s.reg 34),?_,?_,rfl,?_⟩
      · simp [chooseLast,Script.exec,Comparison.target,left,right,nil_,word,assign,Atom.exec,Assignment.eval]
      · simpa [Store.put,lastOf] using left
      · intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl
    | some b =>
      obtain ⟨ah,ar,alk,ax,ay⟩ := liveA a rfl
      obtain ⟨bh,br,blk,bx,by'⟩ := liveB b rfl
      obtain ⟨as_,alook,ap⟩ := fetch ah
      obtain ⟨bs_,blook,bp⟩ := fetch bh
      let t := ((((((s.put 36 (.ptr a.base)).put 37 (.ptr b.base)).put 38 (.scalar a.point.1)).put 39 (.scalar b.point.1)).put 40 (.scalar a.point.2)).put 41 (.scalar b.point.2))
      let u := t.put 0 (if later a.point b.point then .ptr b.addr else .ptr a.addr)
      refine ⟨u,?_,?_,rfl,?_⟩
      · simp only [chooseLast,byColumn,Script.exec,Comparison.target,left,right,nil_,word,Option.map_some,Option.getD_some,
          reduceCtorEq,decide_false,Option.bind_some,Bool.false_eq_true,↓reduceIte]
        by_cases low : a.point.1<b.point.1 <;> by_cases same : a.point.1=b.point.1 <;> by_cases high : a.point.2<b.point.2 <;>
          simp [ops,Script.exec,Atom.exec,assign,Assignment.eval,t,u,Store.put,Function.update,left,right,word,alook,blook,
            ap,bp,alk,blk,ax,ay,bx,by',later,low,same,high]
      · simp [u,lastOf,word,Store.put];split <;> rfl
      · intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem tailRead {h : Storage} {root xs} (t : Thread h root xs) :
    read h root 8=some (word xs.getLast?) := by simpa [nextAt,word,Function.comp_def] using t.backward.1

theorem maxCursor_exec {s : Mem} {I : Inputs} (legal : I.Legal) {A B : List Cell} {l r : ℕ} (loc : Point→ℕ)
    (ap : A.map Cell.point=I.left) (bp : B.map Cell.point=I.right)
    (left : Thread s.heap l A) (right : Thread s.heap r B) (lr : s.reg 16=.ptr l) (rr : s.reg 17=.ptr r)
    (nil_ : s.reg 5=.nil) (own : ∀ c∈A++B,read s.heap c.addr 2=some (.ptr (loc c.point))) :
    ∃ t,maxCursor.exec s=some t ∧ t.reg 0=Publish.encode loc I.visible.getLast? ∧ Kept s t := by
  let a := A.getLast?
  let b := B.getLast?
  let m := (s.put 34 (word a)).put 35 (word b)
  have leftRead := read_exec (d:=34) lr (tailRead left)
  have rightRead := read_exec (s:=s.put 34 (word a)) (b:=17) (d:=35) rr (tailRead right)
  have ⟨t,ans,key,frame⟩ := chooseLast_exec (s:=m) a b rfl rfl nil_
    (fun c hc => SourceSplice.Chain.hasPayload left.cells (List.mem_of_mem_getLast? hc)) (fun c hc => SourceSplice.Chain.hasPayload right.cells (List.mem_of_mem_getLast? hc))
  let v := lastOf Cell.point a b
  have lm : a.map Cell.point=(UpperChain I.left.toFinset).getLast? := by rw [←legal.1,←ap,List.getLast?_map]
  have rm : b.map Cell.point=(UpperChain I.right.toFinset).getLast? := by rw [←legal.2,←bp,List.getLast?_map]
  have projected (x y : Option Cell) : (lastOf Cell.point x y).map Cell.point=lastOf id (x.map Cell.point) (y.map Cell.point) := by
    cases x <;> cases y <;> simp [lastOf];split <;> rfl
  have agree : v.map Cell.point=I.visible.getLast? := by rw [show v=lastOf Cell.point a b from rfl,projected,lm,rm,centerLast];rfl
  have either {x y : Option Cell} {q : Cell} (m : q∈lastOf Cell.point x y) : q∈x ∨ q∈y := by
    cases x <;> cases y <;> simp [lastOf] at m ⊢ <;> grind
  have mem (c) (hc : c∈v) : c∈A++B := List.mem_append.mpr ((either hc).imp List.mem_of_mem_getLast? List.mem_of_mem_getLast?)
  have preserve : Kept s t := ⟨frame.1,fun i hi => (frame.2 i hi).trans (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl)⟩
  have null : t.reg 5=.nil := (preserve.2 5 (by decide)).trans nil_
  simp only [maxCursor,Script.exec,leftRead,Option.bind_some,show word A.getLast?=word a from rfl,rightRead,
    show (s.put 34 (word a)).put 35 (word B.getLast?)=m from rfl,ans]
  cases k : v with
  | none =>
    have zero : t.reg 0=.nil := by simpa [←show v=lastOf Cell.point a b from rfl,k,word] using key
    exact ⟨t,by simp [Comparison.target,zero,null],by simp [←agree,k,Publish.encode,zero],preserve⟩
  | some c =>
    have at_ : t.reg 0=.ptr c.addr := by simpa [←show v=lastOf Cell.point a b from rfl,k,word] using key
    have link := own c (mem c k)
    have hit := read_exec (s:=t) (d:=0) at_ (preserve.1 ▸ link)
    refine ⟨t.put 0 (.ptr (loc c.point)),by simp [Comparison.target,at_,null,hit],by simp [←agree,k,Publish.encode,Store.put],preserve.1,?_⟩
    intro i hi;rw [show (t.put 0 (.ptr (loc c.point))).reg i=t.reg i by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl];exact preserve.2 i hi

theorem pubStart_exec {s : Mem} {I : Inputs} (legal : I.Legal) (loc : Point→ℕ)
    (links : Incoming s.heap I loc) (source : ∀ q∈I.visible,Nonempty (SourcePred s.heap I loc q))
    (pre post : List Point) (eq : I.visible=pre++post) (hi : s.reg 3=Publish.encode loc post.head?)
    {A B : List Cell} {l r : ℕ} (ap : A.map Cell.point=I.left) (bp : B.map Cell.point=I.right)
    (left : Thread s.heap l A) (right : Thread s.heap r B) (lr : s.reg 16=.ptr l) (rr : s.reg 17=.ptr r)
    (nil_ : s.reg 5=.nil) (own : ∀ c∈A++B,read s.heap c.addr 2=some (.ptr (loc c.point))) :
    ∃ t,pubStart.exec s=some t ∧ t.reg 0=Publish.encode loc pre.getLast? ∧ Kept s t := by
  cases post with
  | nil =>
    have nul : s.reg 3=.nil := hi
    obtain ⟨t,ev,out,kept⟩ := maxCursor_exec legal loc ap bp left right lr rr nil_ own
    exact ⟨t,by simp [pubStart,Script.exec,Comparison.target,nul,nil_,ev],by simpa [eq] using out,kept⟩
  | cons p ps =>
    have guard : s.reg 3=.ptr (loc p) := hi
    have mem := eq ▸ List.mem_append_right pre (List.mem_cons_self (a:=p) (l:=ps))
    obtain ⟨src⟩ := source p mem
    let t := s.put 0 (s.reg 3)
    have at_ : t.reg 0=.ptr (loc p) := by simpa [t,Store.put] using guard
    have walk := backward_exec (s:=t) src links mem at_ nil_ (Publish.previous_of_cut eq)
    let u := (t.put 32 (Publish.encode loc pre.getLast?)).put 0 (Publish.encode loc pre.getLast?)
    refine ⟨u,?_,rfl,rfl,?_⟩
    · simp [pubStart,Script.exec,Comparison.target,nil_,guard,assign,Atom.exec,Assignment.eval,t,u,Store.put] at walk ⊢
      rw [walk];rfl
    · intro i member;simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl <;> rfl

/-- Snapshot the two old public neighbors in caller-chosen registers
before their common old middle handle is eligible for reclamation. -/
def saveGuards : Code := .seq (load 0 1 1) (load 0 6 3)

theorem saveGuards_exec {s : Mem} {pre post : List ℕ} {p : ℕ} (prior : Doubly s.heap (pre++p::post))
    (cur : s.reg 0=.ptr p) : saveGuards.exec s=some ((s.put 1 (name pre.getLast?)).put 3 (name post.head?)) := by
  obtain ⟨a,b⟩ := prior.guards
  simp [saveGuards,Script.exec,read_exec (d:=1) cur a,read_exec (s:=s.put 1 (name pre.getLast?)) (b:=0) (d:=3) cur b]

end DCH.Merger.Physical.BridgeCode
