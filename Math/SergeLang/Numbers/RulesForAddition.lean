/-
Copyright (c) 2026 Nikolay Zelenev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolay Zelenev
-/
module
import Mathlib

/-!
-/
namespace SergeLang.Numbers.RulesForAddition

public theorem exercise_1 (a b c d : Int) : (a + b) + (c + d) = (a + d) + (b + c) :=
  calc (a + b) + (c + d)
        = a + (b + (c + d)) := Int.add_assoc a b (c + d)
      _ = a + ((b + c) + d) := by rw [← Int.add_assoc b c d]
      _ = a + (d + (b + c)) := by rw [Int.add_comm (b + c) d]
      _ = (a + d) + (b + c) := (Int.add_assoc a d (b + c)).symm

public theorem exercise_2 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) :=
    calc (a + b) + (c + d)
        = a + (b + (c + d)) := Int.add_assoc a b (c + d)
        _ = a + (b + (d + c)) := by rw [Int.add_comm c d]
        _ = a + ((b + d) + c) := by rw [<- Int.add_assoc b d c]
        _ = a + (c + (b + d)) := by rw [Int.add_comm (b + d) c]
        _ = (a + c) + (b + d) := (Int.add_assoc a c (b + d)).symm

end SergeLang.Numbers.RulesForAddition
