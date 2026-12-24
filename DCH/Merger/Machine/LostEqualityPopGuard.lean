module

public import DCH.Merger.Machine.LostEqualityPushGuard

/-! Follow a phase guard to its predecessor and allocate the
corresponding site. The new record carries the directory stamp and
crossing operand as well as the two optional facing edges. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open scoped Classical
variable {h k : Storage} {P : Set ℕ} {pub : Point→EndRow} {owner : SiteKey→ℕ}
  {ds : List Draft} {d : Draft} {xs : List SiteRow} {rs : Stamps} {stop : Word}

def readGuard : Code := .seq (load 80 6 70) <| .seq (load 80 2 71) <|
  .seq (load 80 4 73) <| .seq (assign (.copy 80 72)) (load 80 1 80)

def popGuard : Routine R F := .seq 5 (readGuard.code 5) emitSite

def Readable (stop : Word) (h : Storage) := stop=.nil ∨ ∃i,stop=.ptr i ∧ i∈h.keys

theorem Readable.allocated {ids} (al : Allocated h k ids) (r : Readable stop h) : Readable stop k := by
  rcases r with r|⟨i,id,live⟩
  · exact .inl r
  · exact .inr ⟨i,id,base_live al live⟩

theorem pop_guard (s : Mem) (d : Draft) (tail : Word)
    (pending : Draft.OnGuard s.heap owner pub d tail) (r : Draft.Ready s.heap P pub d)
    (reserved : ∀i∈P,i∈s.heap.keys) (alive : Readable stop s.heap)
    (built : Built s.heap P owner pub stop ds xs rs)
    (cur : s.reg 80=.ptr (owner d.key)) (top : s.reg 52=headTo stop xs) :
    ∃ (t : Mem) (row : SiteRow),popGuard.Runs s t 25 (s.size+1) ∧
      Allocated s.heap t.heap [row.addr] ∧ Built t.heap P owner pub stop (d::ds) (row::xs) ((row.addr,owner d.key)::rs) ∧
      t.reg 52=.ptr row.addr ∧ t.reg 80=tail ∧ ∀j : Reg,j∉[52,64,70,71,72,73,80] → t.reg j=s.reg j := by
  let a := s.put 70 d.left
  let b := a.put 71 d.right
  let c := b.put 73 (crossingWord pub d.key)
  let e := c.put 72 (s.reg 80)
  let u := e.put 80 tail
  have ea : (load 80 6 70 : Code).exec s=some a := read_exec cur pending.first
  have eb : (load 80 2 71 : Code).exec a=some b := read_exec (s:=a) cur pending.last
  have ec : (load 80 4 73 : Code).exec b=some c := read_exec (s:=b) cur pending.tag
  have ee : (assign (.copy 80 72)).exec c=some e := rfl
  have eu : (load 80 1 80 : Code).exec e=some u := read_exec (s:=e) cur pending.prev
  have step : readGuard.exec s=some u := by simp only [readGuard,Script.exec,ea,eb,ec,ee,eu,Option.bind_some]
  have ends (x y) (m : d.ends=some (x,y)) :
      u.reg 71=.ptr y.addr ∧ x.Stored u.heap ∧ y.Stored u.heap := by
    refine ⟨?_,r.faces _ _ m⟩
    change d.right=_
    simp [Draft.right,m,name]
  obtain ⟨run,links,names,marks,al,head_,frame⟩ := emit_marked u P pub d.key d.ends (owner d.key) stop _
    xs rs built.links built.stamps built.cells built.marks alive (Retained.read_live pending.first)
    reserved rfl rfl cur ends r.public_ r.refs top
  have call := Routine.seq_runs 5 (readGuard.sound 5 step).1 run
  refine ⟨_,⟨fresh u,d.ends⟩,call.mono (by decide) (by change max s.size (s.size+1)≤_;omega),
    al,⟨links,names,?_,?_,?_,marks⟩,head_,frame 80 (by decide),?_⟩
  · simp only [List.map_cons,built.cells]
  · simp only [List.map_cons,built.owners]
  · simp only [List.map_cons,built.ends]
  · intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
    rw [frame j (by simp [m])]
    simp [u,e,c,b,a,Store.put,m]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
