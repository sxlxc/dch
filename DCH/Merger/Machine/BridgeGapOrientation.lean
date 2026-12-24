module

public import DCH.Merger.Machine.BridgeGapCoverage

/-! Select the orientation of a separated bridge from the stored source
headers. Both bypass directories move with their source. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice Overlay BypassTable
open scoped Classical

def exchange (a b : Reg) : Code := .seq (assign (.copy a 44)) (.seq (assign (.copy b a)) (assign (.copy 44 b)))
def exchangeSources : Code := .seq (exchange 16 17) (.seq (exchange 24 26) (exchange 25 27))
def orderSources : Code := .seq gapEnds (.branch (.equal 42 5) .skip (.branch (.equal 43 5) .skip
  (.seq (getX 42 30) (.seq (getX 43 31) (.branch (.less 30 31) .skip exchangeSources)))))
def dispatchGap : Routine R F := .seq 5 (orderSources.code 5) installGap

def exchanged (s : Mem) (a b : Reg) := ((s.put 44 (s.reg a)).put a (s.reg b)).put b (s.reg a)

private theorem exchange_exec (s : Mem) (a b : Reg) (ac : a≠44) (bc : b≠44) :
    (exchange a b).exec s=some (exchanged s a b) := by
  simp [exchange,exchanged,Script.exec,assign,Atom.exec,Assignment.eval,Store.put,Function.update_of_ne bc,Function.update_of_ne ac.symm]

def header (d : Bool) : Reg := if d then 17 else 16
def routed (flip d : Bool) := if flip then !d else d

structure Oriented (s t : Mem) (flip : Bool) : Prop where
  heap : t.heap=s.heap
  publicRegs : ∀ i : Reg, i∈[1,3,5,19] → t.reg i=s.reg i
  sources : ∀ d, t.reg (header d)=s.reg (header (routed flip d))
  bypasses : ∀ d f, t.reg (headReg d f)=s.reg (headReg (routed flip d) f)

theorem exchange_sources_frame (s : Mem) :
    ∃ u, exchangeSources.exec s=some u ∧ Oriented s u true ∧
      ∀ k : Reg,k∉[16,17,24,25,26,27,44] → u.reg k=s.reg k := by
  let a := exchanged s 16 17
  let b := exchanged a 24 26
  let c := exchanged b 25 27
  have ea := exchange_exec s 16 17 (by decide) (by decide)
  have eb := exchange_exec a 24 26 (by decide) (by decide)
  have ec := exchange_exec b 25 27 (by decide) (by decide)
  refine ⟨c,by simp only [exchangeSources,Script.exec,ea,Option.bind_some,show exchanged s 16 17=a from rfl,eb,
    show exchanged a 24 26=b from rfl,ec,c],⟨rfl,?_,?_,?_⟩,?_⟩
  · intro i m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> rfl
  · intro d; cases d <;> rfl
  · intro d f; cases d <;> cases f <;> rfl

  · intro k away
    simp only [List.mem_cons,not_or] at away
    simp [c,b,a,exchanged,Store.put,away]

theorem exchange_sources (s : Mem) :
    ∃ u, exchangeSources.exec s=some u ∧ Oriented s u true := by
  obtain ⟨u,run,oriented,_⟩ := exchange_sources_frame s
  exact ⟨u,run,oriented⟩

def flipFor (xs ys : List Cell) : Bool :=
  match xs.getLast?,ys.head? with
  | some a,some b => decide (b.point.1≤a.point.1)
  | _,_ => false

theorem order_sources_held {s : Mem} {xs ys : List Cell} {lh rh} (lc : Thread s.heap lh xs) (rc : Thread s.heap rh ys)
    (left : s.reg 16=.ptr lh) (right : s.reg 17=.ptr rh) (null : s.reg 5=.nil) :
    ∃ u, orderSources.exec s=some u ∧ Oriented s u (flipFor xs ys) ∧ u.reg 20=s.reg 20 ∧ u.reg 21=s.reg 21 := by
  let u := (s.put 42 (word xs.getLast?)).put 43 (word ys.head?)
  have rd : gapEnds.exec s=some u := endpoint_words lc rc left right
  have plain : Oriented s u false := ⟨rfl,by
    intro k m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> rfl,fun d => by cases d <;> rfl,fun d f => by cases d <;> cases f <;> rfl⟩
  unfold orderSources
  rw [Script.exec,rd,Option.bind_some]
  cases ea : xs.getLast? with
  | none => exact ⟨u,by simp [Script.exec,Comparison.target,u,Store.put,ea,word,null],by simpa [flipFor,ea] using plain,rfl,rfl⟩
  | some a =>
    cases eb : ys.head? with
    | none => exact ⟨u,by simp [Script.exec,Comparison.target,u,Store.put,ea,eb,word,null],by simpa [flipFor,ea,eb] using plain,rfl,rfl⟩
    | some b =>
      let v := (u.put 30 (.ptr a.base)).put 30 (.scalar a.point.1)
      let w := (v.put 31 (.ptr b.base)).put 31 (.scalar b.point.1)
      have x : (getX 42 30).exec u=some v := getX_exec (s:=u) (SourceSplice.Chain.hasPayload lc.cells (List.mem_of_mem_getLast? ea))
        (show u.reg 42=.ptr a.addr by simp [u,Store.put,ea,word])
      have y : (getX 43 31).exec v=some w := getX_exec (s:=v) (SourceSplice.Chain.hasPayload rc.cells (List.mem_of_mem_head? eb))
        (show v.reg 43=.ptr b.addr by simp [v,u,Store.put,eb,word])
      have base : Oriented s w false := ⟨rfl,by
        intro k m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl|rfl <;> rfl,fun d => by cases d <;> rfl,fun d f => by cases d <;> cases f <;> rfl⟩
      have c42 : (Comparison.equal 42 5).target u=some false := by simp [Comparison.target,u,Store.put,ea,word,null]
      have c43 : (Comparison.equal 43 5).target u=some false := by simp [Comparison.target,u,Store.put,eb,word,null]
      simp only [Script.exec,c42,c43,Option.bind_some,Bool.false_eq_true,ite_false,x,y]
      by_cases xy : a.point.1<b.point.1
      · refine ⟨w,?_,by simpa [flipFor,ea,eb,xy.not_ge] using base,rfl,rfl⟩
        simp [Comparison.target,w,v,Store.put,xy]
      · obtain ⟨m,swap,ports,keep⟩ := exchange_sources_frame w
        refine ⟨m,?_,?_,keep 20 (by decide),keep 21 (by decide)⟩
        · have test : (Comparison.less 30 31).target w=some false := by simp [Comparison.target,w,v,Store.put,xy]
          simpa only [test,Option.bind_some,Bool.false_eq_true,ite_false] using swap
        · simp only [flipFor,ea,eb,decide_eq_true (le_of_not_gt xy)]
          exact ⟨ports.heap.trans base.heap,fun k h => (ports.publicRegs k h).trans (base.publicRegs k h),
            fun d => (ports.sources d).trans (base.sources _),fun d f => (ports.bypasses d f).trans (base.bypasses _ _)⟩

theorem order_sources {s : Mem} {xs ys : List Cell} {lh rh} (lc : Thread s.heap lh xs) (rc : Thread s.heap rh ys)
    (left : s.reg 16=.ptr lh) (right : s.reg 17=.ptr rh) (null : s.reg 5=.nil) :
    ∃ u, orderSources.exec s=some u ∧ Oriented s u (flipFor xs ys) := by
  obtain ⟨u,run,ports,_⟩ := order_sources_held lc rc left right null
  exact ⟨u,run,ports⟩

end DCH.Merger.Physical.BridgeCode
