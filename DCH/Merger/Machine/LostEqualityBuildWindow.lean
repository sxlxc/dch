module

public import DCH.Merger.Machine.LostEqualityGuardLoop

/-! Turn the phase output into a marked segment ending at the
unchanged suffix. Keep the old cursors for publication and return the
actual new first and stop pointers. No record in the suffix is visited. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open scoped Classical
variable {h k : Storage} {P : Set ℕ} {pub : Point→EndRow} {owner : SiteKey→ℕ}
  {ds : List Draft} {d : Draft} {xs : List SiteRow} {rs : Stamps} {stop : Word}

def startSites : Code := .seq (assign (.copy 52 94)) <| .seq (assign (.copy 55 52)) guardCheck
def closeSites : Code := ops [.assignment (.copy 52 62),.assignment (.copy 55 63),.assignment (.copy 94 52),
  .assignment (.clear 44),.assignment (.constant 0 54)]
def buildWindow : Routine R F := .seq 5 (startSites.code 5) (.seq 5 guardLoop (closeSites.code 5))

def startState (s : Mem) := ((s.put 94 (s.reg 52)).put 52 (s.reg 55)).put 87 (guardFlag s)
def closeState (s : Mem) :=
  ((((s.put 62 (s.reg 52)).put 63 (s.reg 55)).put 52 (s.reg 94)).put 44 .nil).put 54 (.scalar 0)

def windowSafe (j : Reg) := j∉[44,54,62,63,64,70,71,72,73,80,87,94]

structure WindowRegisters (s t : Mem) (xs : List SiteRow) : Prop where
  head : t.reg 62=headTo (s.reg 55) xs
  end_ : t.reg 63=s.reg 55
  null : t.reg 44=.nil
  zero : t.reg 54=.scalar 0
  keep : ∀j,windowSafe j → t.reg j=s.reg j

theorem build_window (s : Mem) (ds : List Draft) (pending : Pending s.heap owner pub ds.reverse)
    (data : ∀d∈ds,Draft.Ready s.heap P pub d) (reserved : ∀i∈P,i∈s.heap.keys)
    (alive : Readable (s.reg 55) s.heap) (cur : s.reg 80=guardHead owner ds.reverse)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃(t : Mem) (xs : List SiteRow) (rs : Stamps),buildWindow.Runs s t (30*ds.length+19) (s.size+ds.length) ∧
      Allocated s.heap t.heap (xs.map SiteRow.addr) ∧ Built t.heap P owner pub (s.reg 55) ds xs rs ∧
      WindowRegisters s t xs := by
  let a := s.put 94 (s.reg 52)
  let b := a.put 52 (s.reg 55)
  have init : startSites.exec s=some (startState s) := by
    have first : (assign (.copy 52 94)).exec s=some a := rfl
    have second_ : (assign (.copy 55 52)).exec a=some b := rfl
    simp only [startSites,Script.exec,first,second_,Option.bind_some]
    exact guard_check b
  have empty : Built s.heap P owner pub (s.reg 55) [] [] [] := ⟨trivial,trivial,rfl,rfl,rfl,.nil⟩
  obtain ⟨u,rows,stamps,body,al,full,head_,_,keep⟩ :=
    guard_loop (startState s) ds.reverse pending (fun _ m => data _ (List.mem_reverse.mp m))
      reserved alive [] empty cur rfl nil_ zero rfl
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at body full head_
  have close : closeSites.exec u=some (closeState u) := rfl
  have go := Routine.seq_runs 5 (startSites.sound 5 init).1
    (Routine.seq_runs 5 body (closeSites.sound 5 close).1)
  have height : u.size=s.size+ds.length := by
    have sz := al.size
    rw [List.length_map,full.length] at sz
    exact sz
  refine ⟨_,rows,stamps,go.mono ?_ ?_,al,full,head_,keep _ (by unfold loopSafe;decide),rfl,rfl,?_⟩
  · change 6+1+(30*ds.length+1+1+10)≤_
    omega
  · change max s.size (max (s.size+ds.length) u.size)≤_
    omega
  · intro j m
    by_cases saved : j=52
    · subst j
      exact keep 94 (by unfold loopSafe;decide)
    simp only [windowSafe,List.mem_cons,List.not_mem_nil,or_false,not_or] at m
    have eq := keep j (by simp [loopSafe,saved,m])
    simp [closeState,startState,Store.put,m,saved,eq]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
